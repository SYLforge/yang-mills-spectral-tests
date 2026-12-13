"""Exact checks of the negative-coordinate coupling and a frame derivative."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import log2
import json
import numpy as np

rng=np.random.default_rng(3819422)


def check(b):
    if not b:
        raise ArithmeticError("path coupling or frame Jacobian")


def joint(d,h):
    # Positions 0 and d, each chooses a uniform step in 0,...,h-1 backwards.
    p=F(1,h)
    for u in range(h):
        v=(u+d)%h if d<h else u
        yield -u,d-v,p


def coupling():
    pairs=totals=0
    for d,h in product(range(42),[1,2,4,8,16,32,64,128]):
        m=list(joint(d,h))
        check(sorted(x for x,y,p in m)==list(range(1-h,1)))
        check(sorted(y for x,y,p in m)==list(range(d-h+1,d+1)))
        check(sum(p*(y-x) for x,y,p in m)==d)
        check(all((y-x==0 or y-x>=h) for x,y,p in m))
        pairs+=len(m)
        totals+=1
    return pairs,totals


def stage(h):
    # Distribution of displacements at the beginning of the scale.
    p=[F(1)]
    w=1
    while w<h:
        q=[F(0)]*(len(p)+w-1)
        for i,t in enumerate(p):
            for j in range(w):
                q[i+j]+=t/w
        p=q
        w*=2
    q=Counter()
    s=Counter()
    for i,t in enumerate(p):
        for j in range(h):
            q[i+j]+=t/h
            # Expected count of the step crossing each negative edge.
            for z in range(i+1,i+j+1):
                s[z]+=t/h
    bound=max(p)**3*max(s.values(),default=F(0))
    check(sum(p)==sum(q.values())==1 and sum(s.values())==F(h-1,2))
    check(max(q.values())<=max(p)<=F(2,h) and bound<=F(8,h**3))
    return [h,float(max(p)),float(bound),float(sum(s.values()))]


def dot(u,v):
    return np.sum(u*v,axis=-1,keepdims=True)


def mul(a,b):
    x,y=a[...,:1],a[...,1:]
    z,w=b[...,:1],b[...,1:]
    return np.concatenate((x*z-dot(y,w),x*w+z*y+np.cross(y,w)),axis=-1)


def unit(z):
    return z/np.sqrt(dot(z,z))


def star(q):
    return q*np.array([1.,-1.,-1.,-1.])


def frame():
    # Simultaneous variations of one positive link in one thousand paths.
    # The link may occur in either orientation, or not at all.
    I=np.eye(4)[0]
    T=np.eye(4)[2]
    flags=rng.integers(-1,2,1000)
    A,B=rng.normal(size=(2,1000,4))
    C=rng.normal(size=4)
    def estimate(e):
        l,r,q=unit(I+e*A),unit(I+e*B),unit(I+e*C)
        def result(t):
            g=mul(np.cos(t)*I+np.sin(t)*T,q)
            w=np.where((flags==1)[:,None],g,np.where((flags==-1)[:,None],star(g),I))
            return unit(mul(mul(l,w),r).mean(axis=0))
        z=result(0.)
        qdot=mul(T,q)
        w=np.where((flags==1)[:,None],q,np.where((flags==-1)[:,None],star(q),I))
        dv=np.where((flags==1)[:,None],qdot,np.where((flags==-1)[:,None],star(qdot),0.))
        pre=mul(mul(l,w),r).mean(axis=0)
        avg=mul(mul(l,dv),r).mean(axis=0)
        dz=(avg-z*dot(z,avg))/np.linalg.norm(pre)
        r1=mul(dz,star(z))
        dt=2.e-5
        numerical=(result(dt)-result(-dt))/(2*dt)
        scalar=float(flags.mean())*T
        return [e,float(np.linalg.norm(dz-numerical)),float(np.linalg.norm(r1-scalar))]
    table=[estimate(e) for e in [0.,.1,.05,.025,.0125,.00625]]
    check(max(x[1] for x in table)<2e-9 and table[0][2]<1e-14)
    check(.95<log2(table[-2][2]/table[-1][2])<1.05)
    return table


if __name__=="__main__":
    m,n=coupling()
    print(json.dumps(dict(status="PASS",draws=m,couplings=n,columns=
        ["scale","max_start","upper_per_bond","mean_per_axis"],
        rows=[stage(1<<j) for j in range(7)],frame=frame()),indent=2))
