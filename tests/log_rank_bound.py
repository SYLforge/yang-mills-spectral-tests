"""Integer and rational bounds for the *first* nonzero raw count.

Model: a free massless 4D scalar, canonical energy density normalized at
unit time, unit lag, T=1+log n and spatial stride pi. All logs are enclosed
from rational series. No large matrix needs to be built.
"""
from fractions import Fraction as Q
from math import factorial
import json


def need(ok):
    if not ok:
        raise ArithmeticError("bound too weak")


def small_log(y, order=24):
    need(1 <= y <= 2)
    v = (y-1)/(y+1)
    s = 2*sum((v**(2*j+1)/(2*j+1) for j in range(order)), Q(0))
    return s, s+2*v**(2*order+1)/((2*order+1)*(1-v*v))


def log(n):
    k = n.bit_length()-1
    z = small_log(Q(n,1 << k))
    w = small_log(Q(2))
    return tuple(k*u+v for u,v in zip(w,z))


def center(n):
    lo, hi = log(n)
    f = lambda t: n*(t**-7 - (t+1)**-7)/6 - 1
    return f(1+hi), f(1+lo)


def report(pair, scale=10**18):
    return [int(pair[0]*scale//1),int(-((-pair[1]*scale)//1))]


def polynomials():
    # Fourier transform of (T^2+x^2)^(-j), after extracting pi,
    # exp(-T |p|) and T^(1-2j). Apply -(2jT)^(-1) d/dT.
    p = [[Q(1)]]
    for j in range(1,6):
        r = p[-1]+[Q(0)]
        p.append([((2*j-1-k)*v+r[k-1])/(2*j) for k,v in enumerate(r)])
    u = [(p[3]+[0,0])[k]-Q(16,3)*(p[4]+[0])[k]+Q(16,3)*v
         for k,v in enumerate(p[5])]
    need(p[3][0]==Q(5,16))
    need(u==[Q(1,6*factorial(k)) for k in range(6)])
    return [str(x) for x in u]


def first():
    start = 10**10
    last = 322549705890
    first = last+1
    need(log(2)[0]>Q(1,2) and log(start)[0]>23)
    need(1+log(last)[1]<28)
    # Endpoint bounds for n=2 and n=start. Log convexity fills the interval.
    for n,t in [(2,Q(3,2)),(start,Q(24))]:
        need(n*(1+5*t/16)<t**8)
    left, right = center(last), center(first)
    need(left[1] < -Q(13,10**13))
    need(right[0] > Q(8,10**13))
    # The elementary inequalities 8/3 < e < 3 and pi^2 < 10 suffice.
    need(3**5*Q(3,8)**48 < Q(1,2))
    near = Q(8,720*24**2)*Q(19,10)**5*Q(3,8)**22
    far = Q(8,720*24**2)*Q(3,8)
    loss = Q(start,10**6*27*4320*28*29)
    need(near<Q(3,10**13) and far<Q(1,10**5)<Q(1,10**4)<loss)
    sine = Q(10,17280*24*first)
    need(sine<Q(1,10**16)<right[0])
    return {"status":"PASS","model":"massless canonical energy density",
            "fourier_polynomial":polynomials(), "last_zero_count":last,
            "first_positive_count":first, "central_excess_times_1e18":
                [report(left),report(right)],
            "alias_upper_times_1e18":report((near,near))[1],
            "sine_loss_upper_times_1e18":report((sine,sine))[1]}


if __name__ == "__main__":
    print(json.dumps(first(),indent=2))
