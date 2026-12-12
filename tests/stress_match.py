"""Rigorous ball-enclosure witnesses for finite stress-tensor data.

Dependencies: Python 3.12 and python-flint 0.9.0. The scalar fields live in
3+1 dimensions. Only positive real arguments reach the Bessel routines.
All equalities follow from a fixed-point inclusion, not a residual tolerance.
"""

import json
from flint import arb, arb_mat, ctx


# Each row gives two spectra. One has masses 0 and the exact decimal entries
# in "heavy". The other has mass gap "gap" and one adjustable copy of each
# entry in "start". Entries in "start" are only initial guesses.
CASES = (
    ("0.2", "0.36 1.15 2.80", "0.260 1.191 2.719"),
    ("0.06", "0.11 0.2365 0.4108 0.633 0.903 1.2208 1.5865 2",
     "0.07510 0.25593 0.38859 0.66919 0.84936 1.32295 1.47619 2.04270"),
    ("0.03", "0.05 0.099 0.1645 0.2467 0.3453 0.4606 0.5924 0.7408 0.9057 1.0873 1.2853 1.5",
     "0.031334 0.107472 0.157158 0.253193 0.338602 0.467899 0.584459 0.748972 0.898239 1.092531 1.282687 1.500637"),
)


def need(cond, msg):
    if not cond:
        raise ArithmeticError(msg)


def profile(x):
    """(F(x), F'(x)) for K_m(t) = (3/2) pi^(-4) t^(-8) F(mt)."""
    if x.is_zero():
        return arb(1), arb(0)
    need(x > 0, "strictly positive Bessel argument required")
    y, z = x * x.bessel_k(1), x*x * x.bessel_k(2)
    return ((x**4*y*y + 3*x*x*y*z + (6-x*x)*z*z)/24,
            5*x*(x*x*y*y - z*z)/24)


def evaluate(masses):
    n = len(masses)
    totals, rows = [], []
    for t in range(1, n+1):
        vals = [profile(t * m) for m in masses]
        totals.append(sum(v for v, _ in vals))
        rows.extend(t * d for _, d in vals)
    return arb_mat(n, 1, totals), arb_mat(n, n, rows)


def prove(gap, heavy, start):
    g = arb(gap)
    m = list(map(arb, heavy.split()))
    n = len(m)
    vals, _ = evaluate(m)
    # Unknown sum minus target. All input decimal balls contain the exact
    # rational data, even though the denominators need not be dyadic.
    target = vals + arb_mat(n, 1, [1-profile(t*g)[0] for t in range(1, n+1)])
    x = arb_mat(n, 1, list(map(arb, start.split()))).mid()
    # Nothing relies on convergence of these guessed Newton iterates.
    for _ in range(6):
        vals, jac = evaluate(x.entries())
        x = (x - jac.solve(vals - target)).mid()

    fx, jx = evaluate(x.entries())
    r = jx.inv().mid()
    need(not r.det().contains(0), "singular preconditioner")
    eps = arb("1e-28")
    dx = arb_mat(n, 1, [arb(0, eps) for _ in range(n)])
    box = x + dx
    need(all(z > g for z in box.entries()), "gap not isolated")
    _, jbox = evaluate(box.entries())
    identity = arb_mat(n, n, [int(i == j) for i in range(n) for j in range(n)])
    defect = identity - r*jbox
    image = -r*(fx - target) + defect*dx
    # For every input in x+dx, the integral mean-value formula places
    # y - r*f(y) inside x+image. Brouwer gives a fixed point, and r is
    # invertible. The norm test also gives uniqueness in x+dx.
    need(all(dx[i,0].contains_interior(image[i,0]) for i in range(n)),
         "Brouwer box inclusion failed")
    norm = max(sum(abs(defect[i,j]) for j in range(n)).upper() for i in range(n))
    need(norm < 1, "contraction bound failed")
    # F is strictly decreasing since K_2(x) > K_1(x) for x>0. At time
    # 512 the massless summand alone contributes 1, in these units.
    late = (n+1)*profile(512*g)[0]
    need(0 < late and late < arb("0.00001"), "late-time separation failed")
    return {
        "fields_per_theory": n+1,
        "matched_integer_times": [1, n],
        "gapless_masses": ["0", *heavy.split()],
        "gapped_minimum": gap,
        "other_mass_enclosures": [v.str(24) for v in box.entries()],
        "self_map": True,
        "contraction_upper": norm.str(6),
        "gapped_scaled_K512_upper_enclosure": late.str(6),
        "gapless_scaled_K512_lower": 1,
    }


def main():
    ctx.prec = 300
    return {"status": "PASS", "method": "Arb interval fixed-point test",
            "applies_to": "canonical free scalar energy density in 3+1 dimensions",
            "cases": [prove(*case) for case in CASES]}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
