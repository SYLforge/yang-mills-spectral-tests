"""Directional derivatives of framed SU(2) curls, faces and force.

Small periodic algebra check. Paths to a common anchor stop at coordinate
zero. The one-step negative jump at a boundary is clamped there. The test
uses a finite polynomial on the torus and makes no large-volume inference.
"""
from itertools import combinations
import json
import numpy as np

L=5
box=(L,)*4
face=list(combinations(range(4),2))
I=np.eye(2,dtype=complex)
T=np.array([[[1j,0],[0,-1j]],[[0,1],[-1,0]],[[0,1j],[1j,0]]])
rng=np.random.default_rng(82558421)


def need(x):
    if not x:
        raise ArithmeticError("directional derivative check")


def star(x):
    return np.swapaxes(x.conj(),-2,-1)


def shift(x,k,j=1):
    return np.roll(x,-j,axis=k)


def norm(x):
    return np.sqrt(abs(x[...,0,0])**2+abs(x[...,0,1])**2)


def alg(a):
    return np.einsum("...c,cij->...ij",a,T)


def expm(a,h):
    v=norm(a)*h
    return np.cos(v)[...,None,None]*I+(h*np.sinc(v/np.pi))[...,None,None]*a


def inner(x,y):
    return np.sum((x.conj()*y).real)/2


def pathmean(q,dq):
    # Reverse recursion through an ordered terminal segment, then one jump.
    u=np.broadcast_to(I,(*box,2,2)).copy()
    du=np.zeros_like(u)
    X=np.indices(box)
    for jump,axes in [(False,[2,1,0,3]),(True,[3,2,1,0])]:
        for k in axes:
            r=star(shift(q[k],k,-1))
            dr=star(shift(dq[k],k,-1))
            for j in (range(1,2) if jump else range(1,L)):
                mask=(X[k]>=j)[...,None,None]
                v=shift(u,k,-1)
                y=r @ v
                dy=dr @ v+r @ shift(du,k,-1)
                u=np.where(mask,(u+y)/2 if jump else y,u)
                du=np.where(mask,(du+dy)/2 if jump else dy,du)
    m=norm(u)
    need(m.min()>.4)
    z=u/m[...,None,None]
    h=star(z) @ du
    # Differential of projection represented in the output frame.
    R=(h-star(h))/(2*m[...,None,None])
    return z,R


def link(q,z):
    return np.stack([star(z) @ q[i] @ shift(z,i) for i in range(4)])


def measure(a,da):
    p=[]
    dp=[]
    for i,j in face:
        u=a[i] @ shift(a[j],i)
        v=a[j] @ shift(a[i],j)
        h=da[i] @ shift(a[j],i)+a[i] @ shift(da[j],i)
        w=da[j] @ shift(a[i],j)+a[j] @ shift(da[i],j)
        p.append(u @ star(v))
        dp.append(h @ star(v)+u @ star(w))
    return np.stack(p),np.stack(dp)


def codiff(psi):
    a=np.zeros((4,*box,2,2),complex)
    for x,(i,j) in zip(psi,face):
        a[i]+=x-shift(x,j,-1)
        a[j]-=x-shift(x,i,-1)
    return a


def low(u):
    # q Q_2 = 1 - (1-q/16)^32, using the exact polynomial at q=0.
    y=u.copy()
    z=0.
    for _ in range(32):
        z=z+y/16
        y=y/2+sum(shift(y,k,j) for k in range(1,5) for j in [1,-1])/16
    return z


def check(q,eps,ps,u,phi,V):
    z=pathmean(q,np.zeros_like(q))[0]
    a=link(q,z)
    jac=np.empty_like(V)
    jr=np.empty_like(V)
    df=0.
    discrepancy=0.
    force=0.
    for j,f in enumerate(phi):
        raw=z @ f @ star(z)
        dq=raw @ q
        _,R=pathmean(q,dq)
        g=np.stack([R-shift(R,k) for k in range(4)])
        da=np.stack([(f[k]-R) @ a[k]+a[k] @ shift(R,k) for k in range(4)])
        error=da-f+g
        need(float(abs(error).max())>1e-6)
        _,p=measure(a,da)
        for i in range(len(ps)):
            jac[i,j]=inner(ps[i],p)
            jr[i,j]=inner(u[i],da)
            r=V[i,j]+inner(u[i],error)
            discrepancy=max(discrepancy,abs(jr[i,j]-r),abs(inner(u[i],g)))
        # Derivative of the unframed Wilson action in the same directions.
        dact=-measure(q,dq)[1][...,0,0].real.sum()/eps
        pred=-p[...,0,0].real.sum()/eps
        force=max(force,abs(dact-pred))
        def direct(h):
            b=expm(raw,h) @ q
            zz=pathmean(b,np.zeros_like(b))[0]
            aa=link(b,zz)
            pp=measure(aa,np.zeros_like(aa))[0]
            return np.array([[inner(v,pp),inner(x,aa)] for v,x in zip(ps,u)])
        h=2e-5
        y=(direct(h)-direct(-h))/(2*h)
        df=max(df,abs(y-np.stack([jac[:,j],jr[:,j]],axis=-1)).max())
    need(df<3e-9 and discrepancy<1e-11 and force<2e-10)
    return [eps,float(df),float(discrepancy),float(force),
            float(np.linalg.norm(jac-V)),float(np.linalg.norm(jr-V)),
            float(np.linalg.norm(jac-jr)),float(np.linalg.svd(jac,compute_uv=False)[-1])]


def main():
    d=3
    test=alg(rng.standard_normal((d,6,*box,3)))
    ps=np.stack([x/np.sqrt(inner(x,x)) for x in test])
    u=[codiff(x) for x in ps]
    phi=[low(x) for x in u]
    V=np.asarray([[inner(x,y) for y in phi] for x in u])
    lam=np.linalg.eigvalsh(V)
    need(lam.min()>.3 and abs(V-V.T).max()<1.e-12)
    a=alg(rng.normal(size=(4,*box,3)))
    data=[check(expm(a,e),e,ps,u,phi,V) for e in [.025,.0125,.00625,.003125,.0015625]]
    rates=np.log2(np.array(data[-2][4:7])/np.array(data[-1][4:7]))
    need(abs(rates-1).max()<.2 and min(x[-1] for x in data)>.3)
    print(json.dumps(dict(status="PASS",L=L,dimension=d,reference_spectrum=lam.tolist(),
               columns=["amplitude","finite_difference","gradient","action",
                        "faces","linear","nonlinear","least_singular_value"],
               rows=data,orders=rates.tolist()),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
