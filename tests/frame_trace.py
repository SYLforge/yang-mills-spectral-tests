"""Column of the derivative of a projected SU(2) path average.

Enumerate every pair of four-dimensional negative jumps at widths 2 and 4.
Each prefix to a reversed link ends at its positive base. Terminal products
are fixed ordered returns. Compare actual derivatives, their scalar part,
and the first non-scalar correction in a common frame.
"""
from itertools import product
from math import log2
import json
import numpy as np


def need(b):
    if not b:
        raise ArithmeticError("projected path derivative")


def paths(x):
    for first in product(range(2),repeat=4):
        for second in product(range(4),repeat=4):
            y=list(x)
            p=[]
            def backwards(j,n):
                for _ in range(n):
                    y[j]-=1
                    p.append((*y,j))
            for stage in [first,second]:
                for d,n in enumerate(stage):
                    backwards(d,n)
            # Common terminal point with all coordinates negative.
            for d in [3,0,1,2]:
                backwards(d,y[d]+6)
            need(y==[-6]*4)
            yield p


def mul(u,v):
    x,y=u[...,:1],u[...,1:]
    z,w=v[...,:1],v[...,1:]
    return np.concatenate([x*z-(y*w).sum(axis=-1,keepdims=True),
                           x*w+z*y+np.cross(y,w)],axis=-1)


def star(a):
    return a*np.array([1.,-1.,-1.,-1.])


def unit(a):
    return a/np.linalg.norm(a,axis=-1,keepdims=True)


def rotate(a,b):
    return mul(mul(a,b),star(a))


def expansion(a,k):
    v=a*k
    t=np.linalg.norm(v,axis=-1,keepdims=True)
    return np.concatenate([np.cos(t),np.sinc(t/np.pi)*v],axis=-1)


def all_products(P,Q):
    u=np.zeros((len(P),4))
    u[:,0]=1.
    pref=[]
    for k in range(P.shape[1]):
        u=mul(u,star(Q[P[:,k]]))
        pref.append(u)
    return u,np.stack(pref,axis=1)


def main():
    site=(0,0,0,0)
    edge=(-1,0,0,0,0)
    ids={}
    def make(x):
        return np.array([[ids.setdefault(y,len(ids)) for y in p] for p in paths(x)])
    P=make(site)
    R=make(edge[:4])
    i=ids[edge]
    need(not (R==i).any())
    hits,at=np.nonzero(P==i)
    a=np.random.default_rng(931324).normal(size=(len(ids),3))
    bare=-a[P].sum(axis=1)
    ref=-a[R].sum(axis=1).mean(axis=0)
    c=-a[P].cumsum(axis=1)[hits,at]
    v=-(2*c-bare[hits]-bare.mean(axis=0)+2*ref).sum(axis=0)/len(P)
    scalar=-len(hits)/len(P)
    I=np.eye(4)[1:]
    correction=np.cross(v,I[:,1:])
    check=[]
    numerical=0.
    for t in [.04,.02,.01,.005,.0025,.00125]:
        Q=expansion(a,t)
        rr,pre=all_products(P,Q)
        mean=rr.mean(axis=0)
        p=unit(mean)
        q=unit(all_products(R,Q)[0].mean(axis=0))
        Z=rotate(q,I)
        # The negative traversal inserts minus the direction after that edge.
        move=rotate(pre[hits,at,None,:],-Z[None,:,:])
        d=mul(move,rr[hits,None,:]).sum(axis=0)/len(P)
        col=mul(star(p),d)[:,1:]/np.linalg.norm(mean)
        if t==.01:
            h=1.e-5
            for j in range(3):
                def shift(u):
                    v=Q.copy()
                    v[i]=mul(expansion(Z[j,1:],u),Q[i])
                    return unit(all_products(P,v)[0].mean(axis=0))
                v=mul(star(p),(shift(h)-shift(-h))/(2*h))[1:]
                numerical=max(numerical,float(abs(v-col[j]).max()))
        z=col-scalar*np.eye(3)
        check.append([t,float(np.linalg.norm(z)),float(np.linalg.norm(z-t*correction)),
                      float(np.linalg.norm(z+t*correction))])
    orders=[log2(x/y) for x,y in zip(check[-2][1:],check[-1][1:])]
    need(numerical<2e-8 and max(abs(np.asarray(orders)-[1,2,1]))<.05)
    print(json.dumps(dict(status="PASS",paths=len(P),negative_hits=len(hits),
             scalar=scalar,finite_difference=numerical,
             columns=["amplitude","scalar_removed","linear_removed","opposite_sign"],
             errors=check,orders=orders),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
