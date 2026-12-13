"""Finite diagnostics for the center process and the transfer reduction.

Requires only Python 3.12 and numpy. The finite block example is algebraic.
It does not stand in for a Wilson ensemble or a direct computation of the
four-dimensional mass gap.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

from collections import Counter
from itertools import combinations_with_replacement, product
import json
import math
import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("electric-sector diagnostic failed")


def integer_paths():
    checked = 0
    for n in range(2, 11):
        for m in combinations_with_replacement(range(-4, 6), n):
            p = sum(m)
            if not 0 <= p < n:
                continue
            pairs = sum(j-i for a, i in enumerate(m) for j in m[a+1:])
            require(pairs >= p*(n-p))
            require((pairs == p*(n-p)) == (min(m) >= 0 and max(m) <= 1))
            checked += 1
    return checked


def center(n):
    group = list(product(range(n), repeat=3))
    index = {p: i for i, p in enumerate(group)}
    scale = 1/(4*math.sin(math.pi/n)**2)
    # Actual neighbor graph. In Z/2 the two oriented increments coincide.
    gen = np.zeros((n**3, n**3))
    for row, a in enumerate(group):
        for axis in range(3):
            for shift in [-1, 1]:
                b = list(a)
                b[axis] = (b[axis]+shift) % n
                gen[row, index[tuple(b)]] += scale
                gen[row, row] -= scale
    ratios = np.array([sum(math.sin(math.pi*k/n)**2 for k in a)
                       / math.sin(math.pi/n)**2 for a in group])
    eig, U = np.linalg.eigh(-gen)
    err = np.max(np.abs(np.sort(ratios)-eig))
    geo = np.array(group)
    obstest = np.exp(2j*math.pi*geo[:, 0]/n)
    require(err < 5.e-12)
    for t in (.081, .9, 5.4):
        step = (U*np.exp(-t*eig)) @ U.T
        require(np.max(np.abs(step.sum(axis=1)-1)) < 2.e-12)
        require(step.min() >= -1.e-12)
        corr = np.vdot(obstest, step @ obstest)/n**3
        require(abs(corr-math.exp(-t)) < 1.e-12)
        expected = sum(math.exp(-t*(math.sin(math.pi*k/n)
                                    / math.sin(math.pi/n))**2) for k in range(n))**3
        require(abs(np.trace(step)-expected) < 1.e-10)
    if n == 2:
        require(Counter(np.rint(eig)) == {0: 1, 1: 3, 2: 3, 3: 1})
    # Check multi-time Fourier correlation by summing transition probabilities.
    charges = np.array([[1, 0, 1], [0, 1, -1], [-1, -1, 0]])
    obs = np.exp(2j*math.pi/n*(charges @ geo.T))
    rates = [ratios[index[tuple(k % n)]] for k in charges]
    v = obs[2]
    for time, op in ((.73, obs[1]), (.37, obs[0])):
        v = op*(U @ (np.exp(-time*eig)*(U.T @ v)))
    require(abs(v.mean()-math.exp(-.73*rates[2]-.37*rates[0])) < 2.e-12)
    return {"N": n, "states": n**3, "max_error": float(err)}


def finite_schur(n, s):
    """Check the common hopping coefficient after eliminating an exterior.

    At each center take two well coordinates and one exterior coordinate.
    The exterior shifts absolute levels at order s and the hopping at higher order.
    """
    single = np.array([[.82, .11], [.11, .46]])
    coupling = np.array([[.5, .12], [.12, .21]])
    v = np.array([.23, .07])
    w = np.array([.08, .17])
    ext = .33
    active = np.arange(n)
    # Graph eigenvalues of the two oriented nearest-neighbor shifts.
    r = 2*np.cos(2*np.pi*active/n)
    out = []
    for x in r:
        d = math.sqrt(s)*(v+x*w*s**0.5)
        a = single+s*x*coupling
        A = np.block([[a, d[:, None]], [d[None, :], np.array([[ext]])]])
        lam, basis = np.linalg.eigh(A)
        require(lam[0] > 0)
        root = lam[-1]
        K = a+np.outer(d, d)/(root-ext)
        require(abs(np.linalg.eigvalsh(K)[-1]-root) < 1.e-14)
        out.append((a, d, root, basis[:, -1]))
    l0 = out[0][2]
    ref = out[0][3][:2]
    ref = ref/np.linalg.norm(ref)
    Ks, largest = [], []
    for a, d, root, vec in out:
        K = a+np.outer(d, d)/(l0-ext)
        b = np.linalg.eigvalsh(K)[-1]
        exterior_ratio = vec[2]**2/(vec[0]**2+vec[1]**2)
        require(-2.e-14 <= root-b <= (l0-root)*exterior_ratio+2.e-14)
        Ks.append(K)
        largest.append(b)
    first = np.fft.fft(np.array(Ks), axis=0)/n
    J = ref @ first[1].real @ ref
    require(J > 0)
    roots = np.array([row[2] for row in out])
    ratio = np.log(l0/roots)/math.log(l0/roots[1])
    target = (2-r)/(2-r[1])
    spectral = np.max(np.abs((l0-np.array(largest))-(2-r)*J))
    require(spectral < 20*s*s)
    return {"coupling": s, "ratio_error": float(np.max(abs(ratio-target))),
            "first_order_error": float(spectral)}


def main():
    rows = [finite_schur(7, s) for s in [0.02, 0.005, 0.00125, .0003125]]
    require(all(r["ratio_error"] > 2*q["ratio_error"] for r, q in zip(rows, rows[1:])))
    print(json.dumps({"status": "PASS", "integer_paths": integer_paths(),
                      "center": [center(n) for n in range(2, 9)],
                      "schur": rows}, indent=2))


if __name__ == "__main__":
    main()
