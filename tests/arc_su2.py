"""Temporal gauge, two endpoint frames and the signed dyadic defect.

The spatial frame uses just one random common vertex. Temporal links are
not overwritten. All matrices are explicitly transported in complex SU(2).
"""
from itertools import product
from functools import lru_cache
import numpy as np
import json


def need(b):
    if not b:
        raise ArithmeticError("SU(2) temporal arc")


def star(x):
    return x.conj().swapaxes(-1,-2)


def expm(a,e):
    v=np.linalg.norm(a,axis=-1)
    b=a*np.sinc(e*v/np.pi)[...,None]*e
    x=np.cos(e*v)+1j*b[...,0]
    y=b[...,1]+1j*b[...,2]
    return np.stack([x,y,-y.conj(),x.conj()],axis=-1).reshape(x.shape+(2,2))


def mm(q):
    x=q[...,0]+1j*q[...,1]
    y=q[...,2]+1j*q[...,3]
    return np.stack([x,y,-y.conj(),x.conj()],axis=-1).reshape(x.shape+(2,2))


def proj(q):
    return q/np.sqrt(np.sum(abs(q)**2,axis=(-1,-2),keepdims=True)/2)


L=8
n=4
anchor=(4,4,4)
starts=list(product(range(1,4),repeat=3))
common=list(product(range(2,6),repeat=3))


def shifted(x,k,d):
    y=list(x)
    y[k]+=d
    need(0<=y[k]<L)
    return tuple(y)


def series(u):
    # Time ordered products from time zero to each slice.
    t=np.broadcast_to(np.eye(2,dtype=complex),u[3].shape).copy()
    for i in range(n):
        t[i+1]=t[i] @ u[3,i]
    q=np.stack([t @ u[k] @ star(np.roll(t,-1,axis=k+1)) for k in range(3)])
    @lru_cache(maxsize=None)
    def path(x,y):
        v=np.broadcast_to(np.eye(2), (n+1,2,2))
        for k in range(3):
            s=1 if x[k]<y[k] else -1
            while x[k]!=y[k]:
                z=shifted(x,k,s)
                p=q[(k,slice(None))+ (x if s>0 else z)]
                v=v @ (p if s>0 else star(p))
                x=z
        return v
    @lru_cache(maxsize=None)
    def frame(x):
        return star(proj(sum(path(x,b) @ star(path(anchor,b)) for b in common)))
    end=[shifted(x,0,n) for x in starts]
    def allx(xs):
        return np.stack([frame(x) for x in xs],axis=1)
    a,b=allx(starts),allx(end)
    z=np.stack([path(x,y) for x,y in zip(starts,end)],axis=1)
    def action(i,v):
        return (a[i] @ v @ star(b[i])).mean(axis=0)
    J=np.stack([[.5*(action(i,z[i]-z[j])+action(j,z[i]-z[j]))
                 for j in range(n+1)] for i in range(n+1)])
    return J


def loop_linear(a):
    z=0
    for x in starts:
        y=shifted(x,0,n)
        for h in range(n):
            p=shifted(x,0,h)
            z=z+a[(0,0)+p]-a[(0,n)+p]+a[(3,h)+y]-a[(3,h)+x]
    return mm(np.r_[0.,z/len(starts)])


def main():
    rng=np.random.default_rng(666940)
    a=rng.standard_normal((4,n+1,L,L,L,3))
    g=proj(mm(rng.standard_normal((n+1,L,L,L,4))))
    zero=loop_linear(a)
    need(float(np.linalg.norm(zero))>.1)
    rows=[]
    errors=[]
    for e in [.04,.02,.01,.005,.0025]:
        u=expm(a,e)
        J=series(u)
        values=[]
        pieces=0
        for h in [1,2,4]:
            j=sum(J[x,x+h] for x in range(0,n,h))
            change=j if h==1 else sum(J[x,x+h]-J[x,x+h//2]-J[x+h//2,x+h]
                                      for x in range(0,n,h))
            pieces+=change
            values.append(float(np.linalg.norm(change)))
            need(abs(j-pieces).max()<1e-13)
        rows.append([e,*values,float(np.linalg.norm(J[0,n]-e*zero))])
        errors.append(float(abs(J+J.swapaxes(0,1)).max()))
        if e==.02:
            t=np.stack([g @ u[k] @ star(np.roll(g,-1,axis=(k+1)%4))
                        for k in range(4)])
            G=g[(0,)+anchor]
            errors.append(float(abs(series(t)-G @ J @ star(G)).max()))
    order=np.log2(np.array(rows[-2][1:])/np.array(rows[-1][1:]))
    need(max(abs(order-[1,2,2,2]))<.08 and max(errors)<2e-13)
    print(json.dumps(dict(status="PASS",bases=len(starts),anchors=len(common),
             reversal_or_gauge=max(errors),columns=["amplitude","sum","two","four","linear_error"],
             rows=rows,orders=order.tolist()),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
