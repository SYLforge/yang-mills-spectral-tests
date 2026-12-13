"""Compare the exact radial flux integral with the split paths of a dyadic shell.
Deterministic side-by-side quadrature. This is a diagnostic, not interval arithmetic.
"""
import argparse
import json
from math import pi
import numpy as np


def cdf(x):
    q = np.clip(2*x-2.5, 0, 1)
    return q**3*(10-15*q+6*q**2)


def radial_factor(m):
    return (240/pi)*np.maximum(0., (m-1.25)*(1.75-m))**2*m


def integrate_normal(low, high, y, z, rule):
    # Clip at the switch of the largest coordinate and the endpoints
    # of the density support. A single rule across those cuts is inaccurate.
    m = np.maximum(abs(y), abs(z))
    d2 = y*y+z*z
    h = np.clip(m, low, high)
    a = low*np.sqrt(h*h+d2)
    b = h*np.sqrt(low*low+d2)
    out = radial_factor(m)*(h*h-low*low)/((a+b)*np.sqrt((low*low+d2)*(h*h+d2)))
    lo = np.maximum(1.25, h)
    hi = np.minimum(1.75, high)
    half = .5*np.maximum(0., hi-lo)
    for t, weight in rule:
        x = lo+(1+t)*half
        out += half*weight*radial_factor(x)/(x*x+d2)**1.5
    return out


def faces(r):
    # One side of each normal and nonnegative transverse site indices.
    a, b, c = np.indices((int(3.5*r)+2,)*3)
    nr = np.maximum(a+.5, np.maximum(b, c))
    take = (nr >= 1.25*r-1) & (nr <= 3.5*r+1)
    a, b, c = a[take]+.5, b[take], c[take]
    weights = 2*(1+(b != 0).astype(int))*(1+(c != 0).astype(int))
    return a, b, c, weights


def evaluate(r, order, counts):
    a, b, c, weights = faces(r)
    u, w = np.polynomial.legendre.leggauss(order)
    # Check the total outward crossing of a digital cube situated strictly
    # between both endpoint supports, including the half-cell shift.
    cut = (a == 2*r+.5) & (b <= 2*r) & (c <= 2*r)
    assert 1.75*r < 2*r+.5 < 2.5*r
    base = np.zeros_like(a)
    for du, wu in zip(u, w):
        y = b+du/2
        for dv, wv in zip(u, w):
            z = c+dv/2
            m = np.maximum(a, np.maximum(abs(y), abs(z)))
            base += (wu*wv/4)*a*(cdf(m/r)-cdf(m/(2*r)))/(4*pi*(a*a+y*y+z*z)**1.5)
    ref = float(3*np.sum((weights*base)[cut]))
    ref_sq = float(3*r*np.sum(weights*base**2))
    assert abs(ref-1) < 2e-5
    rows = []
    for n in counts:
        split = np.zeros((3, len(a)))
        for j in range(n):
            p = r*(1+j/n)
            q = r*(1+(j+1)/n)
            # Coordinates in the undilated source Z u / |u|_infty.
            low, high = a/q, a/p
            for i, (sy, sz) in enumerate([(p, p), (q, p), (q, q)]):
                # Coordinates already moved have scale q, the others p.
                t = np.zeros_like(a)
                for dv, wv in zip(u, w):
                    y = (b+dv/2)/sy
                    for dd, wd in zip(u, w):
                        z = (c+dd/2)/sz
                        t += wv*wd*integrate_normal(low, high, y, z, zip(u, w))
                split[i] += t/(4*sy*sz)
        total = float(np.sum((split*weights)[:, cut]))
        difference = float(r*np.sum((split-base)**2*weights))
        assert abs(total-1) < .006 and 0 < difference*n**2 < 2.
        rows.append([n, total, difference, difference*n**2])
    assert all(y[2] < x[2] for x, y in zip(rows, rows[1:]))
    return {"radius": r, "order": order, "reference_flux": ref, "r_energy": ref_sq,
            "rows": rows}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--large", action="store_true")
    args = p.parse_args()
    results = [evaluate(r, order, [1, 2, 4, 8, 16])
               for r, order in ([(10, 5), (16, 4)] if args.large else [(3, 5), (3, 7), (6, 4)])]
    if not args.large:
        for x, y in zip(results[0]["rows"], results[1]["rows"]):
            assert abs(x[-1]-y[-1]) < .01
    print(json.dumps({"status": "PASS", "columns": ["steps", "split_flux",
                      "r_times_error_squared", "r_steps_squared_times_error_squared"],
                      "diagnostics": results}, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run without optimization")
    main()
