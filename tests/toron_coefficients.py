"""Numerical finite parts for the four-dimensional SU(2) periodic torus.

Python 3.12, NumPy. All tabulated integrals in this script are floating-point
cubatures. The comparisons of rules and formulas are diagnostics only.
"""

import numpy as np
import math
from functools import lru_cache
from itertools import product
from argparse import ArgumentParser
import json


def require(x):
    if not x:
        raise ArithmeticError("toron test failed")


@lru_cache(None)
def green(L, side):
    z = np.arange(L) * np.pi / L
    lam = 4 * np.sin(z) ** 2
    r = lam[:, None] + lam[None, :]
    v = r[:, :, None, None] + r[None, None, :, :]
    v[0, 0, 0, 0] = 1.0
    q = np.ones(L) * side
    q[1:] = np.sin(side * z[1:]) / np.sin(z[1:])
    return np.sum((q[:, None] * q[None, :]) ** 2 * r * (1 / v).sum(axis=(2, 3))) / L**4


def collapsed(L, phi, sides):
    # phi.shape == (n,4), no origin. Eliminate p_3 by a Chebyshev identity.
    # Each angle has shifted phases 2*pi*k/L + phi/L.
    p = (np.pi * np.arange(L)[None, None, :] + phi[:, :3, None] / 2) / L
    x = 4 * np.sin(p) ** 2
    y = x[:, 0, :, None, None] + x[:, 1, None, :, None] + x[:, 2, None, None, :]
    phi3 = phi[:, 3, None, None, None]
    R = 2 * L * np.arcsinh(np.sqrt(y) * 0.5)
    d = 4 * (np.sinh(R / 2) ** 2 + np.sin(phi3 / 2) ** 2)
    norm2 = np.sum(phi**2, axis=1)
    origin = d[:, 0, 0, 0] / norm2
    base = 4 * np.sin(np.pi * np.arange(L) / L) ** 2
    a = base[:, None, None] + base[None, :, None] + base[None, None, :]
    ref = 4 * np.sinh(L * np.arcsinh(np.sqrt(a) / 2)) ** 2
    ref[0, 0, 0] = 1.0
    ratio = d / ref
    ratio[:, 0, 0, 0] = origin
    mass = np.exp(-2 * np.log(ratio).sum(axis=(1, 2, 3)))
    z = (2 * np.sinh(R) / d) / (L**3 * np.sqrt(y * (y + 4)))
    powers = []
    for i, j, ax in [(0, 1, 3), (0, 2, 2), (1, 2, 1)]:
        powers.append(z.sum(axis=ax) * (x[:, i, :, None] + x[:, j, None, :]))
    values = []
    angular = []
    weights = (0.25, 0.25, 0.5)
    for side in sides:
        P = (np.sin(side * p) / np.sin(p)) ** 2
        v = 0.0
        base_terms = []
        for (i, j), cost, b in zip([(0, 1), (0, 2), (1, 2)], powers, weights):
            q = (cost * P[:, i, :, None] * P[:, j, None, :]).sum(axis=(1, 2))
            direct = side**4 / L**4 * (phi[:, i] ** 2 + phi[:, j] ** 2) / norm2
            v += b * (q - green(L, side) - direct)
            if side == L:
                base_terms.append((b, q, direct))
        values.append(v)
        if side == L:
            angular = base_terms
    return mass, np.stack(values, axis=1), angular


TEST = (0.25, 1.0, 4.0)


def legendre(m):
    t, w = np.polynomial.legendre.leggauss(m)
    return (1 + t) / 2, w / 2


def constant(z, m):
    # Angular integration after diagonalizing the 3x3 Gram matrix.
    x, w = legendre(m)
    u = x[:, None]
    v = x[None, :]
    limit = 2 / (3 + v)
    r = limit * u
    c = (3 + v * v) / 4
    a = (1 - r / limit) * (1 - r * (3 - v) / 2) / (1 - r * c) ** 3

    def avg(r):
        d1 = (1 - r) * (1 + v) / 2 / (1 - c * r)
        d2 = (1 - r) * (1 - v) / 2 / (1 - c * r)
        d3 = r * (1 - v * v) / 4 / (1 - c * r)
        h = x[:, None, None] ** 2
        y = 1 + z * ((1 - h) * d1 + h * d3)
        b = 1 + z * ((1 - h) * d2 + h * d3)
        return np.sum((1 + 0.5 / y + 0.5 / b) / (2 * np.sqrt(y * b)) * w[:, None, None], axis=0)

    # Average q^-3 log q first over the length variable, then the axis.
    q = x[:, None, None]
    ang = x[None, :, None] * np.pi
    b = z * (1 - q * q) * (1 + np.cos(ang) * v) / 2
    if z == 0:
        logmean = 0.0
    else:
        value = (b * (2 + b) - 2 * np.log1p(b)) / (4 * b * (1 + b) ** 2)
        logmean = np.sum(w[:, None, None] * w[None, :, None] * value, axis=(0, 1))[None, :]
    m0 = avg(0.0)
    f = m0 * np.log(limit) + logmean + np.sum((a * avg(r) - m0) * w[:, None] / u, axis=0)[None, :]
    return float(np.sum(2 * v * w * f)), float(np.sum(2 * v * w * m0))


def integrate(L, m):
    sides = sorted(set([1, 2, max(L // 4, 1), L // 2, L]))
    x, w = legendre(m)
    S = np.pi * np.array([x[i] for i in range(m)])
    out = np.zeros(len(sides) + 3)
    laplace = np.zeros(len(TEST))
    q = 0
    inds = np.array([(i, j, k, r) for i, j, k, r in product(range(m), repeat=4) if j <= k])
    for batch in np.array_split(inds, math.ceil(len(inds) * L**3 / 150000)):
        t = S[batch[:, 0]]
        wt = np.prod(w[batch], axis=1) * np.where(batch[:, 1] == batch[:, 2], 1.0, 2.0)
        n = np.column_stack((np.ones(len(t)), x[batch[:, 1:]]))
        phi = n * t[:, None]
        r2 = np.sum(n * n, axis=1)
        wt = wt * 32 / (np.pi**2 * r2 * r2)
        q += wt.sum()
        mass, cost, angular = collapsed(L, phi, sides)
        factors = wt * np.pi / t
        out[0] += np.sum(factors * (mass - 1) + wt * np.log(np.pi * np.sqrt(r2)))
        out[1] += np.sum(factors * mass * np.mean(1 - np.cos(phi / 2), axis=1))
        out[2] += np.sum(factors * mass * np.mean(1 - np.cos(phi / 2), axis=1) ** 2)
        out[3:] += np.sum((factors * mass)[:, None] * cost, axis=0)
        # Take the spherical finite part, including the facet radius term.
        for idx, h in enumerate(TEST):
            base = np.log1p(h) / h
            f = sum(b / (1 + h * a) for b, a, _ in angular)
            f0 = sum(b / (1 + h * a) for b, _, a in angular)
            laplace[idx] += np.sum(
                factors * (mass * (f - base) - (f0 - base))
                + wt * (f0 - base) * np.log(np.pi * np.sqrt(r2))
            )
    E = 0.5772156649015328606
    vals = 4 * out
    vals[0] += E - 4 - np.log(2.0)
    vals[3:] -= np.array(sides, dtype=float) ** 4 / (6 * L**4)
    return q, sides, vals, 4 * laplace


def direct(L, phi, side):
    """All L^4 momenta. No dimension is eliminated in this check."""
    ns = np.array(list(product(range(L), repeat=4)))
    x = 4 * np.sin((2 * np.pi * ns + phi) / (2 * L)) ** 2
    lam = x.sum(axis=1)
    raw = 4 * np.sin(np.pi * ns / L) ** 2
    log_ratio = np.log(raw.sum(axis=1)[1:]).sum() - np.log(lam).sum() - 2 * np.log(L)
    mass = math.exp(2 * log_ratio) * (phi @ phi) ** 2
    P = np.sin(side * (2 * np.pi * ns + phi) / (2 * L)) ** 2 * 4 / x
    vals = []
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        vals.append(np.sum(P[:, i] * P[:, j] * (x[:, i] + x[:, j]) / lam) / L**4)
    return mass, np.array(vals)


def examples(L, order):
    norm, sides, vals, lp = integrate(L, order)
    central = np.array(
        [constant(h, 32)[0] - (2 * np.log(2) - 2.5) * np.log1p(h) / h for h in TEST]
    )
    require(abs(vals[3] + 1 / (6 * L**4)) < 1.0e-8 and abs(norm - 1) < 3.0e-10)
    out = {
        "L": L,
        "rule": order,
        "shift": float(vals[0]),
        "winding_loss": float(vals[1]),
        "winding_loss_squared": float(vals[2]),
        "squares": {
            str(side): [1.5 * green(L, side) + side**4 / (2 * L**4), float(v)]
            for side, v in zip(sides, vals[3:])
        },
        "full_laplace": {str(h): float(v) for h, v in zip(TEST, lp + central)},
    }
    if L == 4:
        prediction = []
        for power in [8, 12, 16, 20, 24]:
            den = power * np.log(2.0) + vals[0]
            prediction.append(
                {
                    "beta": 2**power,
                    "winding_loss": float(vals[1] / den),
                    "full_mean": float(0.5 + vals[-1] / den),
                    "full_laplace": (np.log1p(TEST) / TEST + (lp + central) / den).tolist(),
                }
            )
        out["two_term_example"] = prediction
    return out, np.concatenate((vals, lp))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    args = parser.parse_args()
    checks = 0
    for L in [2, 3, 4, 8]:
        phases = np.array(
            [[0.73, 1.84, 0.52, 1.31], [-2.43, 0.11, 0.59, -2.91], [0.14, 0.39, 0.42, 1.79]]
        )
        mass, cost, ang = collapsed(L, phases, [1, L])
        for j, phi in enumerate(phases):
            m, x = direct(L, phi, L)
            require(abs(m - mass[j]) < 2.0e-8 * max(1, m))
            require(np.max(abs(x - [b[j] for _, b, _ in ang])) < 1.0e-10)
            checks += 1
    require(abs(constant(0.0, 20)[0] - (2 * np.log(2) - 2.5)) < 1.0e-12)
    for h in TEST:
        a, b = constant(h, 28)
        r, s = constant(h, 40)
        require(abs(a - r) + abs(b - s) + abs(s - np.log1p(h) / h) < 1.0e-10)
    rows = []
    for L in [2, 3, 4, 6, 8, 12, 16] if args.large else [2, 3, 4, 6, 8]:
        lo, small = examples(L, 10)
        hi, large = examples(L, 14)
        if L == 4:
            very, extra = examples(L, 20)
            require(np.max(abs(large - extra)) < 1.0e-6)
        hi["max_change"] = float(np.max(abs(large - small)))
        require(hi["max_change"] < 5.0e-5)
        rows.append(hi)
    print(
        json.dumps(
            {
                "status": "PASS",
                "direct_checks": checks,
                "kind": "floating point, no rigorous error bars",
                "columns": ["constant", "inverse shifted log coefficient"],
                "rows": rows,
            },
            indent=2,
            allow_nan=False,
        )
    )


if __name__ == "__main__":
    main()
