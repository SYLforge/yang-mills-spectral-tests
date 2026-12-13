"""Exact rational SU(2) occurrence derivatives, vector scores and current signs."""
from fractions import Fraction as Q
from itertools import product
from math import factorial as fac
from collections import defaultdict
import json


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(t, a):
    return tuple(t*x for x in a)


def diff(a, b):
    return plus(a, scale(-1, b))


def inner(a, b):
    return sum(x*y for x, y in zip(a, b))


def sq(a):
    return inner(a, a)


one = (Q(1), Q(0), Q(0), Q(0))
zero = scale(0, one)
basis = [tuple(Q(j == k) for j in range(4)) for k in (1, 2, 3)]


def mul(a, b):
    s, i, j, k = a
    t, x, y, z = b
    return s*t-i*x-j*y-k*z, s*x+i*t+j*z-k*y, s*y+j*t+k*x-i*z, s*z+k*t+i*y-j*x


def star(a):
    return (a[0], -a[1], -a[2], -a[3])


def cayley(t, u):
    return scale(Q(1)/(1+t*t), plus(scale(1-t*t, one), scale(2*t, u)))


def adj(a, u):
    return mul(mul(a, u), star(a))


def vectors():
    checked = 0
    for i, j, k in product(range(6), range(5), range(4)):
        a = cayley(Q(i-2, 4), basis[k % 3])
        b = cayley(Q(2*j-3, 3), basis[(k+1) % 3])
        c = cayley(Q(k-1, 5), basis[(k+2) % 3])
        n = [scale(Q(1, 3), plus(adj(a, t), scale(2, adj(b, t)))) for t in basis]
        m = [scale(Q(1, 2), plus(adj(b, t), adj(c, t))) for t in basis]
        y = plus(scale(Q(1, 3), a), scale(Q(1, 2), c))
        l = [mul(t, y) for t in basis]
        r = [scale(-1, mul(y, t)) for t in basis]
        g0, g1 = Q(1, 4), Q(1, 12)
        total = g0*sum(map(sq, l+r))
        total += g1*sum(inner(l[p], scale(-1, mul(y, n[p])))+inner(r[p], mul(m[p], y))
                        for p in range(3))
        # Form the conditional Fisher bound separately in four real output directions.
        form = 0
        for d in range(4):
            left = (0,)+tuple(v[d] for v in l)
            right = (0,)+tuple(v[d] for v in r)
            form += g0*(sq(left)+sq(right))
            form += g1*sum(left[p+1]*inner(n[p], right)+right[p+1]*inner(m[p], left)
                           for p in range(3))
        assert total == form and total >= 6*(g0-g1)*sq(y)
        u, v, w, z = n[0], m[1], n[1], m[0]
        p, q, h, t = Q(i, 7), Q(j, 6), Q(k, 4), Q(k+j+1, 10)
        lhs = 2*inner(diff(scale(p, u), scale(q, v)), diff(scale(h, w), scale(t, z)))
        rhs = (p-q)*(h*inner(u, w)-t*inner(v, z))
        rhs += (h-t)*(p*inner(u, w)-q*inner(v, z))
        rhs += (p*t+q*h)*inner(diff(u, v), diff(w, z))
        rhs += (p*t-q*h)*(inner(v, w)-inner(u, z))
        assert lhs == rhs
        checked += 1
    return checked


def go(x, y, order):
    v = list(x)
    for d in order:
        while v[d] != y[d]:
            a = tuple(v)
            s = 1 if v[d] < y[d] else -1
            v[d] += s
            yield (min(a, tuple(v)), d), s


def verify_paths():
    start, end = (0, 0, 0), (1, 0, 0)
    hubs = [(2, 1, 0), (-1, 2, 1), (2, -1, 1), (1, 1, 1), (-1, -1, 0)]
    orders = [(0, 1, 2), (1, 0, 2), (2, 1, 0)]
    paths = [list(go(start, h, order))+list(go(h, end, rev))
             for h in hubs for order, rev in zip(orders, orders[1:]+orders[:1])]
    edges = sorted({e for path in paths for e, _ in path})
    values = {e: cayley(Q(i % 7-3, 9), basis[i % 3]) for i, e in enumerate(edges)}
    def word(path, changed=None, g=one):
        v = one
        for e, sign in path:
            f = mul(g, values[e]) if e == changed else values[e]
            v = mul(v, f if sign == 1 else star(f))
        return v
    coeff = Q(1, len(paths))
    terms = defaultdict(list)
    checked = 0
    for path in paths:
        complete = word(path)
        pre = one
        assert sq(complete) == 1
        local = defaultdict(list)
        for e, sign in path:
            before = pre
            pre = mul(pre, values[e] if sign == 1 else star(values[e]))
            anchor = before if sign == 1 else pre
            vs = tuple(mul(adj(anchor, t), complete) for t in basis)
            assert sum(map(sq, vs)) == 3
            terms[e].append((sign*coeff, vs))
            local[e].append((sign, vs))
        for e, occ in local.items():
            n = len(occ)
            for d, t in enumerate(basis):
                # (1+x^2)^n times the perturbed word has degree at most 2n.
                # Centered interpolation extracts its derivative exactly.
                interp = by_hand = zero
                for j in range(1, n+1):
                    c = Q((-1)**(j+1)*fac(n)**2*(1+j*j)**n, 2*j*fac(n-j)*fac(n+j))
                    interp = plus(interp, scale(c, diff(word(path, e, cayley(j, t)),
                                                        word(path, e, cayley(-j, t)))))
                for sign, vs in occ:
                    by_hand = plus(by_hand, scale(sign, vs[d]))
                assert interp == by_hand
                checked += 1
    val = signed = unsigned = correction = 0
    divergence = defaultdict(Q)
    for (x, d), occ in terms.items():
        f = sum(c for c, _ in occ)
        divergence[x] += f
        y = list(x)
        y[d] += 1
        divergence[tuple(y)] -= f
        signed += 3*f*f
        unsigned += 3*sum(abs(c) for c, _ in occ)**2
        for a in range(3):
            v = zero
            for c, vs in occ:
                v = plus(v, scale(c, vs[a]))
            val += sq(v)
        correction += sum(c*p*sum(sq(diff(v, w)) for v, w in zip(vs, ws))/2
                          for c, vs in occ for p, ws in occ)
    assert {x: v for x, v in divergence.items() if v} == {start: 1, end: -1}
    assert val == signed-correction and signed < unsigned and correction != 0
    return {"paths": len(paths), "links": len(edges), "derivatives": checked,
            "three_times_signed_energy": str(signed), "three_times_unsigned_energy": str(unsigned),
            "actual_gradient_squared": float(val), "signed_correction": float(correction)}


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run without optimization")
    print(json.dumps({"status": "PASS", "directional_scores": vectors(),
                      "transport": verify_paths()}, indent=2))
