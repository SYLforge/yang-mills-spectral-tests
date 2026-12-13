"""Rational checks of the SU(2) angular moments and radial subtraction."""
from fractions import Fraction as Q
from math import comb, factorial
import json


def require(test):
    if not test:
        raise ArithmeticError("reduced angular check failed")


def sphere(i, j):
    # Independent normalized Gaussian moments on S^2.
    k = i+j
    return Q(factorial(2*i)*factorial(2*j)*factorial(k),
             factorial(i)*factorial(j)*factorial(2*k+1))


def moment(k):
    # Expand the angular power before integrating v with weight 2v.
    total = Q(0)
    for i in range(k+1):
        j = k-i
        poly = [0]*(k+1)
        for a in range(i+1):
            for b in range(j+1):
                poly[a+b] += comb(i, a)*comb(j, b)*(-1)**b
        integral = sum(Q(2*x, r+2) for r, x in enumerate(poly))
        total += comb(k, i)*sphere(i, j)*integral/2**k
    return total/(k+1)


def radial(v):
    a, b, c = (3+v)/2, (3-v)/2, (3+v*v)/4
    d = a*b
    A, B = c-d/c, c-3+d/c
    u = 1/a
    h = 1-c*u
    rat = A/c*(1/h-1)+B/(2*c)*(1/h**2-1)
    require(u/h == 4/((3-v)*(1+v)))
    require(2*v*rat == -3*v-4+1/(v+1)-9/(v-3))
    for i in range(1, 12):
        t = u*i/12
        f = (1-a*t)*(1-b*t)/(1-c*t)**3
        require((f-1)/t == c/(1-c*t)+A/(1-c*t)**2+B/(1-c*t)**3)


def main():
    for k in range(41):
        val = moment(k)
        require(comb(k+2, 2)*val == Q(1, k+1))
        require(val == Q(2, (k+1)**2*(k+2)))
    for j in range(1025):
        radial(Q(j, 1024))
    print(json.dumps({"status": "PASS", "angular_orders": 41,
                      "rational_slices": 1025, "partial_fraction_tests": 11275},
                     indent=2))


if __name__ == "__main__":
    main()
