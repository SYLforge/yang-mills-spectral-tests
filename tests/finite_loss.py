"""Exact checks for the finite-dimensional loss paper. Python 3.12+.

The transfer examples below are finite-dimensional spectral models.
They are not relativistic field theories or simulated gauge ensembles.
"""
from fractions import Fraction as Q
import json
from math import prod


def check(ok):
    if not ok:
        raise ArithmeticError("verification failed")


def rank(rows):
    a = [list(map(Q, r)) for r in rows]
    i = 0
    for col in range(len(a[0])):
        j = next((j for j in range(i, len(a)) if a[j][col]), None)
        if j is None:
            continue
        a[i], a[j] = a[j], a[i]
        s = a[i][col]
        for j in range(i + 1, len(a)):
            if a[j][col]:
                q = a[j][col] / s
                a[j] = [u-q*v for u, v in zip(a[j], a[i])]
        i += 1
    return i


def periodic():
    cases = []
    for m in range(2, 13):
        n = m*m
        rows = [[int((j-i) % m == 0) for j in range(n)] for i in range(n)]
        check(rank(rows) == m)
        check(rank([row[:m] for row in rows[:m]]) == m)
        # The matrix acts by summing entries in a residue class.
        check(all(sum(row) == m for row in rows))
        check(all(rows[j] == rows[j % m] for j in range(n)))
        cases.append([n, m, m])
    return cases


def short_time():
    value = lambda s: Q(10, s)**8
    pulse = value(11)-value(12)
    excess = pulse-Q(1, 4)*(1-value(11))
    check(pulse == Q(84227662109375, 360040606269696))
    check(pulse > Q(233, 1000) > Q(3, 16))
    check(excess > Q(9, 100))
    # Derivative bound applied to each interval, followed by the larger one.
    term = 200/(1-Q(100, 64**2))*max(Q(12**2-11**2, 2), Q(11**2-10**2, 8))
    check(term < 2400)
    check(all((2*j+1)**3-(2*j-1)**3 == 24*j*j+2 for j in range(1, 501)))
    row = Q(2400, 64**4)*(24*(1+Q(1, 1))+2*(1+Q(1, 3)))
    check(row < Q(8, 1000))
    check(Q(9, 100)-row > Q(2, 25))
    return {k: str(v) for k, v in dict(pulse=pulse, excess=excess,
                                      tail_factor=term, row_bound=row).items()}


def projected():
    r, tolerance = Q(1, 4), Q(3, 16)
    check(r*(1-r) == tolerance)
    for j in range(1025):
        x = Q(j, 1024)
        check(((1-x)*(x-r) > 0) == (r < x < 1))
        check((x*(1-x) > tolerance) == (r < x < 1-r))
        check((1-x)*(x-r) == (x-x*x)-r*(1-x))
    # Low isolated energy invisible to the fixed-fraction test.
    tiny = Q(1023, 1024)
    check(tiny*(1-tiny) < tolerance and (1-tiny)*(tiny-r) > 0)
    # Additional energies below the candidate but inside the visible interval.
    for n in (1, 2, 4, 8, 16, 32):
        xs = [Q(1, 2)+Q(k, 8*n) for k in range(n)]
        weights = [x*(1-x)-tolerance for x in xs]
        check(min(weights) > 0)
        # Congruence by the square Vandermonde. Its determinant formula
        # gives a strictly positive Gram determinant and all n violations.
        det = prod(xs[j]-xs[i] for j in range(n) for i in range(j))
        check(det**2 * prod(weights) > 0)
    return {"sample_grid":1025, "max_vandermonde":32, "isolated_example":str(tiny)}


if __name__ == "__main__":
    print(json.dumps({"status":"PASS", "short_time":short_time(), "pulse":projected(),
                      "cyclic_size_rank_nonzero_eigenvalue":periodic()}, indent=2))
