"""Enclose the triangular trial coefficients in the planar GL energy.

All sums are over angular frequencies in units of the shortest length.
Using the nonconstant part of the density avoids subtractive cancellation.
"""
from flint import arb,ctx
from itertools import product
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import json


def require(ok):
    if not ok:
        raise ArithmeticError("triangular response certificate")


def length(p,q):
    return p*p+p*q+q*q


def coefficients(k,N=6):
    Q = 4*arb.pi()*k/arb(3).sqrt()
    r = {(i,j):(-1)**(k*i*j % 2)*(-Q*length(i,j)/4).exp()
         for i,j in product(range(-N,N+1),repeat=2) if i or j}

    def upper(n):
        return 24*n**3*(-3*Q*n*n/16).exp()

    # This bounds sum of B_pq*|r_pq| outside the index square.
    require(upper(N+2)<upper(N+1)/2)
    err = 2*upper(N+1)
    total = sum(length(*z)*abs(t) for z,t in r.items())+err
    require(total < 2)
    e2 = arb(0,(2*err*total).upper())
    e3 = arb(0,(3*err*total**2).upper())
    S = e2+sum(t*t for t in r.values())
    a0 = e2+sum(t*t/length(*z) for z,t in r.items())
    c0 = e2+sum(t*t*length(*z) for z,t in r.items())
    x,y,z = e3,e3,e3
    for (i,j),p in r.items():
        for (u,v),q in r.items():
            at = -i-u,-j-v
            if at in r:
                fac = p*q*r[at]
                b = length(*at)
                x += fac/b
                y += fac
                z += fac*b
    A = ((1-S)*a0+x)/Q
    B = S-S*S+y
    C = (c0+z/2)*Q
    require(A>0 and B>0 and C>0 and S>0)
    require(err < arb("1e-22")*S)
    return Q,S,A,B,C


def two_component():
    case = run_path(str(Path(__file__).with_name("rank_minorant.py")))
    p = [F(x,case["scale"]) for x in case["coef"]]
    P = case["laguerre"](p)
    B = case["laguerre"]([(-1)**j*x for j,x in enumerate(p)])
    case["positive_ray"]([1-P[0]]+[-x for x in P[1:]])
    case["positive_ray"](B)
    lo = B[0]/2-P[0]
    hi = F(423896,10**8)
    require(coefficients(2)[1]*hi.denominator<hi.numerator)
    require(0<lo<hi<1)
    out = []
    for sig in (0,1):
        bounds = [(1/(1+sig+t), t/(2*(1+sig)*(1+sig+t)), t/(1+sig+t)**2)
                  for t in [lo,hi]]
        # The mean is decreasing, while the energy and variance are
        # increasing on this interval.
        def enclose(x,y):
            n = 10**9
            return [str(F(int(x*n),n)),str(F(1+int(y*n),n))]
        out.append({"sigma":sig,"mean":enclose(bounds[1][0],bounds[0][0]),
                    "delta":enclose(bounds[0][1],bounds[1][1]),
                    "variance":enclose(bounds[0][2],bounds[1][2])})
    return out


def main():
    ctx.prec = 512
    rows = []
    for k in (1,2,3,4,6,8,12,16,24,32,64):
        Q,S,A,B,C = coefficients(k)
        # g=2, lambda=1. The slope here is the gain of a trial.
        require(Q*A/S > arb(".4") and B/S > arb(".4") and C/(S*Q) < 2)
        d = []
        for sigma in (0,1):
            m = 1/(1+sigma+S)
            delta = S*m/(2*(1+sigma))
            slope = m**3*(2*A+B**2/C)
            d.extend([delta,slope])
        values = [S,Q*A/S,B/S,C/(Q*S),B/C]+d
        require(all(t.rad() < t*arb("1e-18") for t in values))
        rows.append([k]+[t.str(16) for t in values])
    print(json.dumps({"status":"PASS","rank_two_bounds":two_component(),
                      "index_radius":6,"g":2,"lambda":1,
                      "columns":["k","S","Q A/S","B/S","C/(Q S)","gamma",
                                 "Gibbs_delta","Gibbs_trial_gain",
                                 "fixed_delta","fixed_trial_gain"],"rows":rows},indent=2))


if __name__=="__main__":
    main()
