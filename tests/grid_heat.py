"""Independent SU(2) integrations for the separated and parallel edge tests.
Use a quaternion expansion in the four real coordinates of every edge.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import math
import runpy
import json
from flint import arb, ctx


def qtable():
    lib = runpy.run_path(str(Path(__file__).with_name("coulomb_paths.py")))
    basis = [lib["one"], *lib["basis"]]
    forms = {lib["scale"](s, b): (i, s) for i, b in enumerate(basis) for s in [-1, 1]}
    return [[forms[lib["mul"](u, v)] for v in basis] for u in basis]


def scalar_polynomial(word, table):
    """Signed edge labels start at one. Use each edge at most once per word."""
    assert len({abs(i) for i in word}) == len(word) and 0 not in word
    a = []
    for ids in product(range(4), repeat=len(word)):
        cur, sign = 0, 1
        for label, part in zip(word, ids):
            cur, sgn = table[cur][part]
            sign *= (-sgn if label < 0 and part else sgn)
        if cur == 0:
            a.append((dict(zip(map(abs, word), ids)), sign))
    return a


def integrate(f, g, power):
    # A heat variable with parameter z=exp(-t/2).
    # Its scalar coordinate has mean z^3. The three others have zero means.
    # The second moment matrix is diagonal in the real basis.
    total = 0
    for p, v in f:
        for q, w in g:
            coeff = Q(v*w)
            for e in p.keys() | q.keys():
                a, b, z = p.get(e), q.get(e), power[e]
                if a is None or b is None:
                    if (b if a is None else a) != 0:
                        coeff = 0
                        break
                    coeff *= z**3
                elif a != b:
                    coeff = 0
                    break
                else:
                    coeff *= (1+3*z**8)/4 if a == 0 else (1-z**8)/4
            total += coeff
    return total


def compare():
    table, unit = qtable(), [({}, 1)]
    # One common edge, in both relative orientations and at different offsets.
    a = scalar_polynomial([1, 2, -3, -4], table)
    options = [[5, 6, -7, -2], [6, -7, 2, 5], [6, 5, -2, -7], [-7, 5, -6, 2]]
    words = [scalar_polynomial(x, table) for x in options]
    same = scalar_polynomial([4, 3, -2, -1], table)
    results = []
    for m in range(6):
        v = {j: Q(1+(m+3*j) % 11, 11) for j in range(1, 8)}
        z = v[2]
        fa = integrate(a, unit, v)
        assert fa == math.prod(v[e]**3 for e in range(1, 5))
        assert integrate(a, same, v) == (1+3*math.prod(v[e]**8 for e in range(1, 5)))/4
        other = math.prod(x**3 for j, x in v.items() if j != 2)
        for word in words:
            joint = integrate(a, word, v)
            assert joint == other*(1+3*z**8)/4
            cov = joint-fa*integrate(word, unit, v)
            assert cov == other*(1-z**2)**2*(1+2*z**2+3*z**4)/4
        results.append(str(cov))
    return {"patterns": len(options)*len(results), "covariances": results}


def spectral_bound(b, length, cutoff=20):
    # Uniform over beta>=1. For the single-link six-staple bound at length>=b*beta
    # use Bernoulli to dominate the jth term by (j+1)^2(1+j(j+2)/6)^(-b/2).
    assert b % 2 == 0 and length in [1, 2]
    d = 6*length
    total = sum(Q((j+1)**2) * Q(d, d+j*(j+2))**(b//2) for j in range(1, cutoff))
    tail = Q(d**(b//2), (b-3)*cutoff**(b-3))
    return total+tail


def rates():
    # g(0) from the bounded Bessel integration of wilson_green.py
    ctx.prec = 580
    h = runpy.run_path(str(Path(__file__).with_name("wilson_green.py")))
    g = h["green"]((0, 0, 0))
    line = (-3*g/2).exp()
    single = line**4
    double = line**6 * (1+3*(-4*g).exp())/4
    normal = (-3*(g-h["green"]((0, 0, 1)))).exp()
    assert double > single**2 and normal > line**2
    return {name: value.str(17) for name, value in
            [("one_square", single), ("pair_sharing_one_edge", double),
             ("covariance", double-single**2), ("nearest_pair", normal),
             ("separated_pair", line**2)]}


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run without optimization")
    bounds = [[b, float(spectral_bound(b, 1)), float(spectral_bound(b, 2))]
              for b in (32, 64, 128, 256)]
    assert spectral_bound(64, 1) < Q(1, 100000)
    assert spectral_bound(128, 1) < Q(1, 40000000000)
    print(json.dumps({"status": "PASS", "integration": compare(), "predictions": rates(),
                      "columns": ["length_multiple", "six_staples", "twelve_bound"],
                      "upper_bounds": bounds}, indent=2))
