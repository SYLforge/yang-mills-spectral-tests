"""Discrete annihilating law. Fourier sums, residue moments and finite tails."""
from math import pi,sin,cos,fsum
from pathlib import Path
from random import Random
import runpy
import json

api=runpy.run_path(str(Path(__file__).resolve().parents[1]/"numerics/random_gap.py"))
p=api["packet"]
q=api["density_q"]


def check(b):
    if not b:
        raise ArithmeticError("parity probability or moment identity")


def kernel(m,t):
    a=pi/m
    def h(y):
        z=a-abs((y+pi)%(2*pi)-pi)
        if z<=0:
            return 0.
        return sin((m-1)*z)/(m-1)-sin((m+1)*z)/(m+1)
    return (h(t)+(-1)**(m-1)*h(t+pi))/h(0.)


def direct(m,k):
    if (k-m+1)%2:
        return 0.
    # h_k from the two cosine transforms of the half pulse.
    a=pi/m
    h0=2*m*sin(a)/(m*m-1)
    def f(b):
        if abs(k)==b:
            return a*sin(b*a)/(2*b)
        return (cos(a*k)-cos(a*b))/(b*b-k*k)
    return 2*(f(m-1)-f(m+1))/(pi*h0)


def mesh(m):
    a=pi/m
    n=320*m
    vals=[p(m,k) for k in range(n+1)]
    check(min(vals)>=0)
    # For positive k>=2m, 2*p(m,k) <= 7*m^3/k^4.
    bounds=[7*m**3/(3*n**3),7*m**3/(2*n*n),7*m**3/n]
    envelope=max((2 if k else 1)*v/q(k,m) for k,v in enumerate(vals) if v)
    check(envelope<3.)
    err=max(abs(vals[k]-direct(m,k)) for k in range(4*m+1))
    check(err<1e-12)
    total=vals[0]+2*fsum(vals[1:])
    second=2*fsum(v*k*k for k,v in enumerate(vals))
    check(1-2e-13<=total+bounds[0] and total<=1+2e-13)
    check(0<=m*m-1-second<=bounds[2])
    worst=[0.,0.,0.]
    for k in range((m-1)%2,2*m,2):
        iv=range(k-n,n+1,2*m)
        for s,want in enumerate([1/m,0.,(m*m-1)/m]):
            obs=fsum(u**s*vals[abs(u)] for u in iv)
            worst[s]=max(worst[s],abs(want-obs))
            check(abs(want-obs)<=bounds[s]+1e-11)
    # The critical classes are supported on the two adjacent representatives.
    check(all(p(m,m-1+2*m*j)==0. for j in range(-6,7) if j not in (-1,0)))
    f_error=0.
    for i in range(201):
        t=pi*i/200
        y=vals[0]+2*fsum(v*cos(t*k) for k,v in enumerate(vals) if k)
        f_error=max(f_error,abs(y-kernel(m,t)))
    check(f_error<=bounds[0]+1e-12)
    return dict(m=m,cutoff=n,envelope=envelope,coefficient_error=err,
           residue_errors=worst,tail_bounds=bounds,total=total,
           quadratic_cost=second,target=m*m-1,transform_error=f_error)


def main():
    rng=Random(781092)
    m=12
    a=pi/m
    d=[api["zero"](rng,m) for _ in range(60000)]
    observed=[fsum(cos(t*x) for x in d)/len(d) for t in [a,1.5*a,.876,pi/2]]
    check(max(map(abs,observed))<.02 and all(x%2==1 for x in d))
    print(json.dumps(dict(status="PASS",rows=[mesh(n) for n in (3,4,5,8,11,12,21,32,96)],
        mean_cosine=observed,draws=len(d),largest_draw=max(d)),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
