"""Finite antisymmetric transport calculation on reversible quaternion links.
All inequalities except display formatting are checked over the rationals.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import runpy
import json

lib = runpy.run_path(str(Path(__file__).with_name("coulomb_paths.py")))
mul, star, one, zero, basis, plus, scale, diff, inner, sq = [
    lib[x] for x in ["mul", "star", "one", "zero", "basis", "plus", "scale", "diff", "inner", "sq"]]
points = range(3)
group = [scale(s, e) for e in [one, *basis] for s in (1, -1)]


def qsum(it):
    a = zero
    for x in it:
        a = plus(a, x)
    return a


def matrix(f):
    return [[f(i, j) for j in points] for i in points]


def mm(a, b, add=sum, times=lambda x, y: x*y):
    return matrix(lambda i, j: add(times(a[i][k], b[k][j]) for k in points))


def trace(a):
    return sum(a[i][i] for i in points)


def powers(a, ident, n, *op):
    p = [matrix(lambda i, j: ident if i == j else scale(0, ident) if op else Q(0))]
    for _ in range(n):
        p.append(mm(a, p[-1], *op))
    return p


def check():
    # Nonnegative coefficients b_i(q) give positive projected transfers:
    # W_ij(q)=sum_x b_i(qx)b_j(x). Its quaternion Fourier matrix is B_i B_j^*.
    co = [[9, 2, 3, 1, 2, 1, 5, 1], [2, 3, 12, 1, 1, 1, 1, 2],
          [3, 1, 1, 4, 2, 9, 3, 2]]
    b = [{x: v for x, v in zip(group, row)} for row in co]
    def data(i, j):
        return [sum(b[i][mul(q, x)]*b[j][x] for x in group)+(13 if i == j and q == one else 0)
                for q in group]
    w = matrix(data)
    t = matrix(lambda i, j: Q(sum(w[i][j])))
    a = matrix(lambda i, j: qsum(scale(r, x) for r, x in zip(w[i][j], group)))
    m = matrix(lambda i, j: scale(1/t[i][j], a[i][j]))
    p = [one, basis[1], (Q(1, 2), Q(1, 2), Q(-1, 2), Q(1, 2))]
    e = matrix(lambda i, j: diff(mul(m[i][j], p[j]), p[i]))
    f = matrix(lambda i, j: [diff(e[i][j], mul(q, e[j][i])) for q in group])
    h = matrix(lambda i, j: qsum(scale(r, x) for r, x in zip(w[i][j], f[i][j])))
    y = matrix(lambda i, j: scale(1/t[i][j], h[i][j]))
    v = matrix(lambda i, j: sum(r*sq(x) for r, x in zip(w[i][j], f[i][j]))/t[i][j])
    for i, j in product(points, repeat=2):
        assert a[i][j] == star(a[j][i]) and 0 < sq(m[i][j]) < 1
        assert y[i][j] == diff(e[i][j], mul(m[i][j], e[j][i]))
        for u, x in enumerate(group):
            inv = group.index(star(x))
            assert w[i][j][u] == w[j][i][inv]
            assert f[i][j][u] == scale(-1, mul(x, f[j][i][inv]))
    total = []
    for n in (4, 6):
        ts, qs = powers(t, Q(1), n), powers(a, one, n, qsum, mul)
        z = trace(ts[n])
        predicted = []
        for lag in range(1, n):
            r = mm(qs[lag-1], h, qsum, mul)
            g = matrix(lambda i, j: sum(inner(h[k][i], r[k][j]) for k in points))
            predicted.append(-trace(mm(ts[n-lag-1], g))/z)
        costs, direct = [Q(0)]*n, [Q(0)]*n
        norm = prob = 0
        for word in product(points, repeat=n):
            pairs = list(zip(word, word[1:]+word[:1]))
            weight = Q(1, z)
            for i, j in pairs:
                weight *= t[i][j]
            prob += weight
            transform = one
            acc, drift = zero, zero
            for k, (i, j) in enumerate(pairs):
                acc = plus(acc, mul(transform, y[i][j]))
                drift = plus(drift, scale(1-sq(m[i][j]), mul(transform, p[i])))
                transform = mul(transform, m[i][j])
                assert acc == plus(scale(2, diff(mul(transform, p[j]), p[word[0]])), drift)
                costs[k] += weight*sq(acc)
            i, j = pairs[0]
            norm += weight*v[i][j]
            left = qsum(scale(Q(r, t[i][j]), mul(star(x), value))
                        for x, r, value in zip(group, w[i][j], f[i][j]))
            mid = one
            for lag in range(1, n):
                u, v0 = pairs[lag]
                direct[lag] += weight*inner(left, mul(mid, y[u][v0]))
                mid = mul(mid, m[u][v0])
        assert prob == 1 and direct[1:] == predicted and max(predicted) < 0
        bounds = []
        for k in range(1, n+1):
            second = k*norm+2*sum((k-j)*direct[j] for j in range(1, k))
            assert 0 <= costs[k-1] <= second <= k*norm
            bounds.append([k, float(costs[k-1]), float(second), float(k*norm)])
        total.append({"period": n, "paths": 3**n, "lag_terms": list(map(float, predicted)),
                      "columns": ["length", "conditioned", "unconditioned", "diagonal"],
                      "bounds": bounds})
    return total


def failing_example():
    # With a symmetric non-PSD transfer [[1,3],[3,1]], the lag-two sign can reverse.
    lag, norm = 0, 0
    for x, y, z, w in product(range(2), repeat=4):
        mass = 3**((x != y)+(y != z)+(z != w)+(w != x))
        norm += mass
        lag += mass*(x-y)*(z-w)
    q = Q(lag, norm)
    assert q > 0
    return str(q)


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run without optimization")
    print(json.dumps({"status": "PASS", "cycles": check(), "nonpositive_transfer_lag_two":
                      failing_example()}, indent=2))
