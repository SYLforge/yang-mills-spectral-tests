"""Exact tests for the Gaussian tilt, a transfer with an endpoint projector, and a fan.
Run with Python 3.11 or later. No third-party packages. No stochastic inputs.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial
import json


def creator(p, u, h):
    """Polynomial factor of (z - h/2 d_z)(p(z)g_u(z)), where h=1/beta."""
    z = [Q(0)]*(len(p)+1)
    for k, a in enumerate(p):
        z[k] -= u*a
        z[k+1] += 2*a
        if k:
            z[k-1] -= h*k*a/2
    return z


def cross(u, v, h, n):
    """Direct one-coordinate product integral divided by <g_u,g_v>."""
    mu = (u+v)/2
    moments = [Q(1), mu]
    for k in range(2, 2*n+1):
        moments.append(mu*moments[-1]+(k-1)*h*moments[-2]/4)
    def polys(a):
        result = [[Q(1)]]
        for _ in range(n):
            result.append(creator(result[-1], a, h))
        return result
    return [[sum(a*b*moments[i+j] for i, a in enumerate(p) for j, b in enumerate(q))
             for q in polys(v)] for p in polys(u)]


def polynomial(n, u, dx=0, dy=0):
    """Mixed derivative of (2+x*y)^n."""
    return sum(comb(n, k)*2**(n-k)*comb(k, dx)*factorial(dx)*comb(k, dy)*factorial(dy)
               * u[0]**(k-dx)*u[1]**(k-dy) for k in range(max(dx, dy), n+1))


def test_gram():
    points = [(Q(1), Q(-1)), (Q(3, 5), Q(-4, 5)), (Q(0), Q(0)), (Q(-5, 13), Q(12, 13))]
    count = 0
    for h in [Q(1), Q(1, 7), Q(1, 113)]:
        for u in points:
            for v in points:
                x, y = [cross(a, b, h, 6) for a, b in zip(u, v)]
                for n in range(1, 7):
                    c = [comb(n, k)*2**(n-k) for k in range(n+1)]
                    val = sum(a*b*x[i][j]*y[i][j]
                              for i, a in enumerate(c) for j, b in enumerate(c))
                    ordered = sum(h**(i+j)*polynomial(n, u, i, j)*polynomial(n, v, i, j)
                                  / (factorial(i)*factorial(j))
                                  for i in range(n+1) for j in range(n+1))
                    assert sum(a*x[0][j]*y[0][j] for j, a in enumerate(c)) == polynomial(n, u)
                    assert val == ordered
                    count += 1
    return count


def prod(a, b):
    bt = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in bt] for row in a]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def power(a, k):
    if k == 1:
        return a
    p = power(a, k//2)
    p = prod(p, p)
    return prod(p, a) if k % 2 else p


def test_projector():
    # Q8 as the eight signed coordinate axes of R^4, beta=2 log(2).
    # A single open link, K on counting measure. T keeps only constants.
    # 18/25 < 1/beta by log(2)=2*atanh(1/3) and a geometric tail.
    z = Q(1, 3)
    assert 4*(z+z**3/3+z**5/(5*(1-z*z))) < Q(25, 18)
    h = Q(18, 25)
    q = [[Q(1) if i == j else Q(1, 16) if i == (j ^ 1) else Q(1, 4)
          for j in range(8)] for i in range(8)]
    t = [[sum(row)/8]*8 for row in q]
    assert prod(q, t) == prod(t, t) == prod(t, q)
    ratios = []
    for n in range(1, 6):
        b = [3**n, 1]+[2**n]*6
        a = [[x*Q(b[i], b[j]) for j, x in enumerate(row)] for i, row in enumerate(q)]
        f2 = sum(h**k*comb(n, k)**2*factorial(k) for k in range(n+1))
        for m in [4, 6, 8, 10]:
            k0 = trace(power(q, m))
            tp = trace(power(t, m))
            assert trace(power(prod(list(zip(*a)), a), m//2)) <= f2**(m//2)*k0
            for r in range(1, m):
                val = trace(prod(power(a, r), power(t, m-r)))
                assert tp < val and val**m <= f2**(m*r//2)*k0**r*tp**(m-r)
                ratios.append(float(val/tp))
    return len(ratios), max(ratios)


def test_turns():
    rows = []
    for j in range(1, 14):
        v = 2**j
        # Each horizontal edge in any one row. Sum axes first, then rows.
        horiz = sum((x+1)**2 for x in range(v//2))*Q(8, v**3)
        horiz += sum((v-1-x)**2 for x in range(v))*Q(2, v**3)
        assert horiz == 1+Q(1, v**2)
        h = [0]*v
        for u in range(v):
            h[u//2] += 1
            h[u] -= 1
        total = pos = 0
        for y, a in enumerate(h):
            pos += a
            assert pos == min(y+1, v-1-y)
            total += pos**2
        fixed = Q(total, v**2)
        randomized = fixed/v
        assert fixed == Q(v, 12)+Q(1, 6*v)
        assert randomized == Q(1, 12)+Q(1, 6*v**2)
        if j in (1, 3, 6, 10, 13):
            rows.append([v, str(horiz), str(fixed), str(randomized)])
    return rows


def test_rounding():
    count = 0
    @lru_cache(None)
    def coarse(x, v):
        assert x % (v//2) == 0
        a = (x//v)*v
        return (a, a) if a == x else (a, a+v)
    for x in range(-129, 129):
        dist = {(x, x+1): Q(1)}
        for j in range(1, 11):
            v = 2**j
            new = {}
            for (a, b), p in dist.items():
                for i, k in zip(coarse(a, v), coarse(b, v)):
                    assert i <= k and k-i <= v
                    new[i, k] = new.get((i, k), 0)+p/2
            dist = new
            assert sum(p for (a, b), p in dist.items() if a != b) == Q(1, v)
            count += 1
    return count


if __name__ == "__main__":
    assert __debug__
    print(json.dumps({"gram_cases": test_gram(), "projected_arcs_and_max_ratio": test_projector(),
                      "v_horizontal_fixed_randomized": test_turns(),
                      "coupled_rounding": test_rounding(), "status": "PASS"}, indent=2))
