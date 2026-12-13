"""Interval certificate for the cubic critical spacing and its finite-size law.

Uses the odd reciprocal lattice and Arb via python-flint 0.9.
The sign and uniqueness proof is in checkerboard.pdf. The companion
checkerboard_direct.py uses only integer arithmetic on the spatial lattice.
"""
from collections import Counter
from itertools import product
from fractions import Fraction
import json
from flint import arb, ctx


def require(cond):
    if not cond:
        raise ArithmeticError("uncertified enclosure")


def odd_shells(cut):
    values = range(1, 2*cut, 2)
    return Counter(i*i+j*j+k*k for i, j, k in product(values, repeat=3))


def tail(cut):
    # Simultaneous absolute error before the three distinct prefactors.
    # q >= (2j+1)/2 here. For j >= cut, q >= 1.
    # Each summand is <= 132000 exp(-9q). See the manuscript.
    require(cut >= 1)
    require(27*3**3 < 2*8**3 and Fraction(8, 3)**9 > 64**2)
    count = (2*cut+2)**3 - (2*cut)**3
    return arb(264000 * count) / (64**(2*cut+1))


def folded(a, cut=16):
    require(a >= 5 and a <= 6)
    pi = arb.pi()
    require(pi > 3)
    step = pi/a
    value, slope, lap = arb(0), arb(0), arb(0)
    shells = odd_shells(cut)
    require(sum(shells.values()) == cut**3)
    for n, count in sorted(shells.items()):
        q = step*arb(n).sqrt()
        # Eight sign choices are included in coeff.
        for s, coeff in [(10,-2), (11,10), (12,-8)]:
            z = s*q
            r = coeff*count*(arb(10)/s)**5*(-z).exp()
            value += r*(z**2 + 3*z + 3)
            slope += r*(z**3 - 2*z**2 - 9*z - 9)
            lap += r*s**2*(z**2 - 3*z - 3)
    ball = arb(0, tail(cut))
    pref = (pi**2)*1000/(24*a**3)
    return pref*(value+ball), pref*(slope+ball)/a, pref*(lap+ball)/(6*a*a)


def verify():
    ctx.prec = 256
    lo = arb("5.10085540661140649411101008241926730")
    hi = arb("5.10085540661140649411101008241926731")
    left, right = folded(lo)[0], folded(hi)[0]
    require(left < 0 < right)
    _, d, c = folded(lo.union(hi))
    shift = 3*arb.pi()**2*c/d
    density = (d/c)**(arb(3)/2)/(6*arb.pi()**2)
    require(arb("0.00323290405") < d < arb("0.00323290406"))
    require(arb("0.00149958197") < c < arb("0.00149958198"))
    require(arb("13.73404276") < shift < arb("13.73404277"))
    require(arb("0.05345433") < density < arb("0.05345434"))
    at6 = folded(arb(6))[0]
    require(arb("0.00573699") < at6 < arb("0.00573700"))
    return {"status":"PASS", "precision_bits":ctx.prec,
            "cut":16, "odd_shells":len(odd_shells(16)),
            "unscaled_tail":str(tail(16)), "lower":str(lo), "upper":str(hi),
            "left_corner":str(left), "right_corner":str(right),
            "corner_at_six":str(at6), "spacing_derivative":str(d),
            "quadratic_coefficient":str(c), "finite_size":str(shift),
            "negative_fraction":str(density)}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
