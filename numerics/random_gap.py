"""Sample data-independent parity update counts for Gaussian comparisons.

A word is represented by its number of alternating reflections and first
parity, or by a gap between endpoint heatbaths. No external package needed.
The infinite sampler uses floating-point transforms; proofs use exact laws.
"""
from argparse import ArgumentParser
from math import pi, sin, floor, log1p, expm1
from random import Random
import json


def capped(rng, n, theta):
    """Absolute magnetization of a periodic sign chain of length n."""
    if n<1 or not 0<theta<pi/2:
        raise ValueError("need a positive cap and 0 < theta < pi/2")
    w = sin(theta)
    p = w/(1+w)
    while True:
        # Global sign does not affect the absolute magnetization.
        spin = 1
        total = 0
        for _ in range(n):
            total += spin
            if rng.random()<p:
                spin = -spin
        if spin==1:
            return abs(total)


def packet(m,k):
    """Mass at a signed integer k for the mesh pi/m."""
    if m<3:
        raise ValueError("need m >= 3")
    k = abs(k)
    if (k-m+1)%2:
        return 0.
    a = pi/m
    A,B = m-1,m+1
    # Multiply the two entire quotients sin(a*(k-C)/2)/(k-C).
    # Integer reduction preserves exact zeros in far residues.
    def ratio(C):
        t = k-C
        if not t:
            return a/2
        u = t%(4*m)
        if u%(2*m)==0:
            return 0.
        if u>2*m:
            u -= 4*m
        return sin((pi/2)*(u/m))/t
    return 8*(m*m-1)/(pi*sin(a)) * ratio(A)*ratio(B)/((k+A)*(k+B))


def density_q(k,m):
    """Three quarters on the central parity grid, one quarter in the tail."""
    if k<2*m:
        return 0. if (k-m+1)%2 else .75/m
    return .25*(2*m/k)**3*(-expm1(-3*log1p(1/k)))


def zero(rng,m):
    """Draw |K| by rejection from a bounded part and a Pareto tail."""
    if m<3:
        raise ValueError("need m >= 3")
    while True:
        if rng.random()<.75:
            k = (m-1)%2+2*rng.randrange(m)
        else:
            k = 2*m+floor(2*m*expm1(-log1p(-rng.random())/3))
        p = (1 if k==0 else 2)*packet(m,k)
        fraction = p/(3*density_q(k,m))
        if not 0<=fraction<=1:
            raise ArithmeticError("packet envelope or roundoff")
        if rng.random()<fraction:
            return k


def word(d,first,refresh):
    if refresh:
        return dict(first_parity=first,steps=d+1,alternating=True,
                    heatbaths=([1,d+1] if d else [1]),gap=d)
    return dict(first_parity=first,steps=d,alternating=True,heatbaths=[])


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--seed", type=int,default=51283)
    p.add_argument("--draws", type=int,default=12)
    p.add_argument("--m", type=int,default=12,help="lower angle pi/m")
    p.add_argument("--cap", type=int,help="Chebyshev cap instead of an unbounded count")
    p.add_argument("--refresh", action="store_true",help="add endpoint heatbaths")
    args=p.parse_args()
    if args.m<3 or args.draws<1:
        raise ValueError("need m>=3 and positive draw count")
    rng = Random(args.seed)
    rows=[]
    for _ in range(args.draws):
        d = (zero(rng,args.m) if args.cap is None else
             capped(rng,args.cap,pi/args.m))
        rows.append(word(d,rng.randrange(2),args.refresh))
    print(json.dumps(dict(status="PASS",m=args.m,cap=args.cap,words=rows),
                     indent=2,allow_nan=False))


if __name__=="__main__":
    main()
