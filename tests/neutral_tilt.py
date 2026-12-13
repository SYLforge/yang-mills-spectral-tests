"""Exercise the spacetime change of variables on small SU(N) fixtures.

In a local patch evaluate dyadic averages of axes, both signs of a
finite displacement, the sum of action costs and the response of the
observable in neutral_transport.py. This does not sample a Wilson law.
"""
from itertools import product
from pathlib import Path
import json
import runpy
import numpy as np

lib = runpy.run_path(str(Path(__file__).with_name("neutral_transport.py")))
adj, star, observe, group = [lib[x] for x in ("adj","star","observe","group")]


def require(ok):
    if not ok:
        raise ArithmeticError("tilt check")


def route(A, start, end):
    a=list(start)
    p=np.eye(A.shape[-1],dtype=complex)
    for axis in range(len(a)):
        while a[axis]<end[axis]:
            p=p@A[tuple(a)+(axis,)]
            a[axis]+=1
        while a[axis]>end[axis]:
            a[axis]-=1
            p=p@star(A[tuple(a)+(axis,)])
    return p


def axes(A,r,base):
    # The transverse coordinates in the patch are shifted by +r.
    origin=(0,r,r,r)
    anchor=(0,0,0)
    back=route(A,(0,0,0,0),origin)
    xi=np.zeros((r,4*r+1,4*r+1,4*r+1,A.shape[-1],A.shape[-1]),complex)
    trunk=np.eye(A.shape[-1])
    for i in range(2*r):
        if i>=r:
            transverse=A[i,:,:,:,1:,:,:]
            U=star(trunk)@back
            g=4*r
            fields={z:adj(route(transverse,z,anchor)@U,base)
                    for z in product([0,g],repeat=3)}
            while g>1:
                h=g//2
                nxt={}
                for z in product(range(0,4*r+1,h),repeat=3):
                    opts=[(j,) if j%g==0 else (j-h,j+h) for j in z]
                    vals=[adj(route(transverse,z,y),fields[y]) for y in product(*opts)]
                    nxt[z]=sum(vals)/len(vals)
                fields=nxt
                g=h
            for (y,z,t),v in fields.items():
                dist=max(0,r-y,r-z,y-2*r+1,z-2*r+1,abs(t-r))
                xi[i-r,y,z,t]=v*max(0,1-dist/r)
        trunk=trunk@A[i,0,0,0,0]
    return xi


def exp_skew(a):
    x,u=np.linalg.eigh(-1j*a)
    return (u*np.exp(1j*x)[...,None,:])@star(u)


def changed(a, H, r, angle):
    u=a.copy()
    u[r:2*r,:4*r+1,:4*r+1,:4*r+1,0]=exp_skew(angle*H/r)@u[r:2*r,:4*r+1,:4*r+1,:4*r+1,0]
    return u


def action(a, r, H):
    n=a.shape[-1]
    def sq(x):
        return np.sum(abs(x)**2,axis=(-2,-1))/n
    terms=[]
    terms2=[]
    x=a[r:2*r,:4*r+1,:4*r+1,:4*r+1,0]
    for j in range(1,4):
        s=[slice(None)]*4
        s[j]=slice(None,-1)
        s=tuple(s)
        right=list(s)
        right[j]=slice(1,None)
        right=tuple(right)
        b=a[r:2*r,:4*r+1,:4*r+1,:4*r+1,j][s]
        c=a[r+1:2*r+1,:4*r+1,:4*r+1,:4*r+1,j][s]
        plaquette=(x[s]@c)@star(b@x[right])
        terms.append(sq(plaquette-np.eye(n)).ravel())
        terms2.append(sq(H[s]-adj(b,H[right])).ravel())
    return np.concatenate(terms),np.concatenate(terms2)


def sample(n,r):
    shape=(4*r,5*r,4*r+1,4*r+1)
    rng=np.random.default_rng(145*n+r)
    a=group(rng,(*shape,4),n,0.0015/r)
    A=group(rng,shape,n,3)
    for j in range(4):
        a[...,j,:,:]=A@a[...,j,:,:]@star(np.roll(A,-1,axis=j))
    v=np.zeros((n,n),complex)
    v[0,0]=1j
    v[1,1]=-1j
    v*=np.sqrt(n/2)
    H=axes(a,r,v)
    alpha=.045
    def obs(u):
        return observe(u[:,r:5*r,r:2*r,r,:3],r,alpha)
    base=obs(a)
    p0,cost=action(a,r,H)
    del A
    plus=changed(a,H,r,alpha)
    hp=axes(plus,r,v)
    axis_error=float(abs(H-hp).max())
    require(axis_error<1e-13)
    inv_error=float(abs(changed(plus,hp,r,-alpha)-a).max())
    require(inv_error<1e-11)
    right=obs(plus)
    p1,_=action(plus,r,H)
    del plus
    minus=changed(a,H,r,-alpha)
    left=obs(minus)
    p2,_=action(minus,r,H)
    # Decrease in w = 1 - |P-I|^2/2 for the two signs.
    loss=(p1+p2)/2-p0
    bound=(alpha/r)**2*((1+np.sqrt(n))*cost+np.sqrt(n)*p0)
    require((loss-bound).max()<2e-12 and loss.sum()<bound.sum())
    require((max(right,left)-base)/alpha>.2)
    return {"N":n,"r":r,"plaquettes":int(len(loss)),"relative_cost":float(loss.sum()/bound.sum()),
            "gain":float((max(right,left)-base)/alpha),
            "axes_error":axis_error, "inverse_error":inv_error}


if __name__=="__main__":
    print(json.dumps({"status":"PASS","tests":[sample(N,r)
                        for r in (2,4) for N in (2,3)]},indent=2))
