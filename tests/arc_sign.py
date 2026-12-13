"""Exact path sums on periodic arcs with and without a sign under reversal.

The two positive kernels are different. Projection is used only on the
closing segment. A separate two-state example drops spectral positivity.
"""
from itertools import product
from math import prod
from random import Random
import json
import numpy as np


def check(b):
    if not b:
        raise ArithmeticError("time reversal, block cross or sign control")


def power(K,n):
    return np.linalg.matrix_power(K,n)


def flux(z,b,x,y):
    return sum((u[x]-u[y])*(v[x]+v[y]) for u,v in zip(z,b))


def defect(z,b,x,y,w):
    d=flux(z,b,x,w)-flux(z,b,x,y)-flux(z,b,y,w)
    u=sum((v[w]-v[y])*(a[x]-a[y])+(v[x]-v[y])*(a[y]-a[w])
          for a,v in zip(z,b))
    check(d==u)
    return d


def integ(K,h,current):
    A=np.zeros_like(K)
    for p in product(range(len(K)),repeat=h+1):
        w=prod(K[x,y] for x,y in zip(p,p[1:]))
        A[p[0],p[-1]]+=w*current(p)
    return A


def run(seed):
    rng=Random(seed)
    n=4
    def matrix():
        return np.array([[rng.randrange(1,6) for _ in range(n)] for _ in range(n)],
                        dtype=object)
    G=matrix()
    H=G @ G.T
    P=np.eye(n,dtype=object)[[1,0,3,2]]
    K=2*(H+P @ H @ P)
    T=(K+K @ P)//2
    check(np.array_equal(K @ T,T @ T) and np.any(K!=T))
    b,z=matrix(),matrix()
    def odd(p):
        return flux(z,b,*p) if len(p)==2 else defect(z,b,p[0],p[len(p)//2],p[-1])
    def even(p):
        return abs(odd(p))
    m=14
    signs=[]
    for h in [1,2,4]:
        A=integ(K,h,odd)
        F=integ(K,h,even)
        Q=integ(K,h,lambda p:odd(p)**2)
        check(np.array_equal(A,-A.T) and np.array_equal(F,F.T))
        var=(Q @ power(T,m-h)).trace()
        for d in range(m-2*h):
            x=power(K,d)
            y=power(T,m-2*h-d)
            neg=(A @ x @ A @ y).trace()
            pos=(F @ x @ F @ y).trace()
            check(-var<=neg<=0<=pos<=var)
            signs.append((neg,pos))
        if h==2:
            # Direct sum over a path of six steps and three disjoint blocks.
            s=0
            t=0
            total=0
            close=power(T,m-6)
            for p in product(range(n),repeat=7):
                w=close[p[-1],p[0]]*prod(K[x,y] for x,y in zip(p,p[1:]))
                u=[odd(p[j:j+3]) for j in (0,2,4)]
                s+=w*sum(u)**2
                t+=w*sum(x*x for x in u)
                total+=w
            check(total==power(T,m).trace() and 0<=s<=t==3*var)
            cross=2*(2*(A @ A @ power(T,m-4)).trace()+
                      (A @ power(K,2) @ A @ power(T,m-6)).trace())
            check(s==t+cross)
            ratio=s/t
    return signs,ratio


def main():
    signs=[]
    ratios=[]
    for j in range(12):
        v,r=run(871+23*j)
        signs.extend(v)
        ratios.append(r)
    neg=sum(a<0 for a,b in signs)
    pos=sum(b>0 for a,b in signs)
    check(neg>0 and pos>0)
    # Positive entries, but eigenvalues 4 and -2.
    K=np.array([[1,3],[3,1]],dtype=object)
    A=np.array([[0,3],[-3,0]],dtype=object)
    T=np.array([[2,2],[2,2]],dtype=object)
    fail=(A @ K @ A @ T).trace()
    check(fail==72)
    print(json.dumps(dict(status="PASS",systems=len(ratios),paths=4**7*len(ratios),
        paired_signs=len(signs),strictly_negative=neg,strictly_positive=pos,
        sum_to_diagonal=[float(min(ratios)),float(max(ratios))],
        indefinite_cross=fail),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
