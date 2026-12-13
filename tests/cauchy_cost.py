"""Enclose the |D| Rayleigh constant on an interval, using python-flint.

A finite trial gives a lower bound for the largest inverse eigenvalue.
A residual and a tail bound give the other direction. The trial vector
is only a source of test coefficients. All reported enclosures use Arb.
"""
import json
from math import fsum
from flint import arb, ctx


def check(b):
    if not b:
        raise ArithmeticError("interval certificate failed")


def gram(i, j):
    # Positive odd indices only.
    return arb(1)/(1-(i-j)**2)-arb(1)/(1-(i+j)**2)


def trial(idx):
    G = [[1./(1-(i-j)**2)-1./(1-(i+j)**2) for j in idx] for i in idx]
    v = [1.]+[0.]*(len(idx)-1)
    for _ in range(45):
        r = [fsum(m*z for m,z in zip(row,v))/i for row,i in zip(G,idx)]
        v = [z/r[0] for z in r]
    # Specify exact dyadic coefficients before interval verification.
    return [arb(round(z*2**60))/2**60 for z in v]


def compute(n):
    check(n%2==1)
    pi = arb.pi()
    idx = range(1,n+1,2)
    v = trial(idx)
    t = 5*n+1
    w = [sum(gram(i,j)*c for j,c in zip(idx,v)) for i in range(1,t,2)]
    energy = pi/2*sum(i*c*c for i,c in zip(idx,v))
    norm = sum(b*c for b,c in zip(w,v))
    sigma = norm/energy
    check(sigma>.5)
    residual = arb(0)
    for i,z in zip(range(1,t,2),w):
        if i<=n:
            z -= sigma*pi/2*i*v[(i-1)//2]
        residual += z*z/i
    size = sum(j*abs(c) for j,c in zip(idx,v))
    # For i>t>=5*n, |G_ij| <= 8*j/i^3. Include all i in the integral bound.
    tail = 64*size*size/(6*t**6)
    sq = 2*(residual+tail)/(pi*energy)
    top = sigma+sq/(sigma-arb(1)/2)
    value = (2/top).union(2/sigma)
    check(value.is_finite() and sq>=0 and value>2 and value<3)
    return value,dict(n=n,cutoff=t,rayleigh=sigma.str(22),
                      squared_residual_upper=sq.str(16),
                      mean_constant=value.str(24))


def main():
    ctx.prec=192
    vals = [compute(n) for n in [7,15,31,63,127,255,511]]
    for k,(x,_) in enumerate(vals):
        check(x.overlaps(vals[-1][0]))
        if k:
            check(x.rad()<vals[k-1][0].rad()/10)
    a=vals[-1][0]
    p=arb.pi()
    cost = 2*p.si()-4/p
    check(cost>a and cost.is_finite())
    print(json.dumps(dict(status="PASS",bits=ctx.prec,
                         cosine_mean=cost.str(24),
                         rows=[v[1] for v in vals]),indent=2))


if __name__=="__main__":
    main()
