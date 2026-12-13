"""Two endpoints and arbitrary Hermite degree on one or more planes."""
from itertools import product
from math import pi,cos,sin,acos,cosh,acosh
from pathlib import Path
import runpy
import json
import numpy as np

api=runpy.run_path(str(Path(__file__).resolve().parents[1]/"numerics/random_gap.py"))


def check(b):
    if not b:
        raise ArithmeticError("Gaussian endpoint calculation")


def axis(t,s):
    return np.array([cos(t/2),s*sin(t/2)])


def raw(t,d,s):
    def P(r):
        u=axis(t,r)
        return np.outer(u,u)
    B=P(s)
    for _ in range(d-1):
        s=-s
        B=B @ (2*P(s)-np.eye(2))
    return B @ P(-s)


def tensor(z):
    B=1.
    for w in z:
        B=np.kron(B,w)
    return B


def kernel_case(m):
    a=pi/m
    d=np.arange(1,200*m,2)
    p=np.array([2*api["packet"](m,int(x)) for x in d])
    tail=7/(3*200**3)
    bound=(1+cos(a)**2)/4
    angles=(a,.5*(a+pi/2),pi/2)
    err=peak=linear=0.
    tests=0
    for k in range(1,6):
        for t in product(angles,repeat=k):
            amp=float(p @ np.prod(np.cos(np.outer(d,t)),axis=1))
            U,V=[tensor(axis(x,s) for x in t) for s in [-1,1]]
            A=amp*(np.outer(U,V)+np.outer(V,U))/2
            norm=float(np.linalg.svd(A,compute_uv=False)[0])
            expected=abs(amp)*(1+np.prod(np.cos(t)))/2
            err=max(err,abs(norm-expected))
            if k==1:
                linear=max(linear,norm)
            peak=max(peak,norm)
            tests+=1
    check(linear<tail and abs(peak-bound)<tail and err<5e-14)
    return dict(m=m,cutoff=200*m,tests=tests,expected=bound,
                largest=peak,linear=linear,formula_error=float(err),tail=tail)


def endpoints():
    z=0.
    for d in range(1,20,2):
        for t in [(.11,),(.11,.57),(.21,.83,1.29),(.34,.34,.78,1.41)]:
            U,V=[tensor(axis(x,s) for x in t) for s in [-1,1]]
            ref=sum(tensor(raw(x,d,s) for x in t) for s in (-1,1))/2
            ans=(np.outer(U,V)+np.outer(V,U))/2*np.prod(np.cos(d*np.array(t)))
            z=max(z,float(abs(ref-ans).max()))
    check(z<1e-13)
    return z


def capped(n,a):
    x=cos(2*a)
    base=cosh(n*acosh(1/x))
    linear=cosh(n*acosh(cos(a)/x))/base
    second=(1+1/base)/2
    # independent Laurent coefficients by the sign-count recurrence
    b=sin(2*a)
    g={0:2.}
    h={1:1.,-1:1.}
    for j in range(2,n+1):
        u={k:h.get(k-1,0.)+h.get(k+1,0.)-(1-b*b)*g.get(k,0.)
           for k in range(-j,j+1,2)}
        g,h=h,u
    w=np.array([v/sum(h.values()) for v in h.values()])
    d=np.array(list(h.keys()))
    check(min(w)>-1e-10)
    # Include extremizers of the two forms at t=a and an interior point.
    t=np.array([a,*np.linspace(a,pi/2,513),.5*acos(x*cos(2*pi/n))])
    A=np.cos(np.outer(t,d))
    check(abs(float(abs(A @ w).max())-linear)<1e-8)
    check(abs(float(((A*A) @ w).max())-second)<1e-8)
    return dict(cap=n,theta=a,linear=linear,second=second,
                optimal_fixed_orientation=bool(linear<=second))


if __name__=="__main__":
    print(json.dumps(dict(status="PASS",direct_error=endpoints(),
                           rows=[kernel_case(m) for m in (4,6,10,16)],
                           hard_cap=[capped(n,j/n) for n in [9,17,23] for j in [1,2,3]]),
                     indent=2,allow_nan=False))
