"""Check twisted rectangular responses directly on link and face arrays.

Complex coordinates describe one adjoint root. Spatial and temporal
directions are treated alike. No FFT or transfer simulation is used.
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"
from itertools import combinations
import json
import math
from pathlib import Path
import runpy
import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("torus Hessian diagnostic failed")


def link_row(L, phases, a, b):
    # Differentiate an ordered product using parallel transport from the
    # base to the source of each positive link, also on reversed segments.
    x = [0]*4
    row = np.zeros((4, L, L, L, L), complex)
    phase = np.exp(1j*np.array(phases)/L)
    u = complex(1.)
    for i, length in [(0, a), (1, b), (0, -a), (1, -b)]:
        for _ in range(abs(length)):
            if length < 0:
                x[i] = (x[i]-1) % L
                u *= np.conjugate(phase[i])
            row[(i, *x)] += u if length > 0 else -u
            if length > 0:
                x[i] = (x[i]+1) % L
                u *= phase[i]
    require(x == [0]*4 and abs(u-1) < 1.e-12)
    return row.ravel()


def check(L, angle):
    volume = L**4
    ids = np.arange(volume).reshape((L,)*4)
    I = np.eye(volume)
    ds = [np.exp(1j*angle[j]/L)*I[np.roll(ids, -1, axis=j).ravel()]-I for j in range(4)]
    curl = np.zeros((6, volume, 4, volume), complex)
    for k, (i, j) in enumerate(combinations(range(4), 2)):
        curl[k, :, i, :] = -ds[j]
        curl[k, :, j, :] = ds[i]
    C = curl.reshape(6*volume, 4*volume)
    h = C.T.conj() @ C
    ev, U = np.linalg.eigh(h)
    grad = np.vstack(ds)
    scalar = np.linalg.eigvalsh(grad.T.conj() @ grad)
    good = ev > 1.e-9
    nonzero = scalar[scalar > 1.e-9]
    require(len(nonzero) == volume-(not any(angle)))
    require(np.max(np.abs(ev[good]-np.repeat(nonzero, 3))) < 1.e-11)
    S = U[:, good]/np.sqrt(ev[good])
    modes = np.array(list(np.ndindex((L,)*4)))
    p = (2*np.pi*modes+np.array(angle))/L
    e = 4*np.sin(p/2)**2
    k = e.sum(axis=1)
    denom = np.where(k > 0, k, 1.)
    r = 0.
    for a in range(1, L+1):
        for b in range(1, L+1):
            j = link_row(L, angle, a, b)
            require(np.max(abs(j @ grad)) < 1.e-11)
            actual = np.linalg.norm(j @ S)**2
            rect = np.ones(volume, complex)
            for axis, span in enumerate([a, b]):
                rect *= sum(np.exp(1j*z*p[:, axis]) for z in range(span))
            target = np.mean(abs(rect)**2*(e[:, 0]+e[:, 1])/denom)
            r = max(r, abs(target-actual))
    require(r < 2.e-10)
    return [L, angle, int(good.sum()), L**2, float(r), float(np.log(nonzero).sum())]


def main():
    other = runpy.run_path(str(Path(__file__).with_name("toron_coefficients.py")))
    rows = []
    for L in [2, 3, 4]:
        ref = check(L, [0.]*4)
        rows.append(ref)
        for angle in [[.5, .23, -.61, 1.1], [1.84, 2., 1.14, -1.7]]:
            row = check(L, angle)
            actual = math.exp(2*(ref[-1]-row[-1]-2*math.log(L)))
            scaled, _, _ = other["collapsed"](L, np.array([angle]), [L])
            target = scaled[0]/np.linalg.norm(angle)**4
            require(abs(actual/target-1) < 1.e-9)
            rows.append(row)
    print(json.dumps({"status": "PASS", "rectangle_checks": sum(v[3] for v in rows),
                      "density_checks": 6, "rows": rows}, indent=2))


if __name__ == "__main__":
    main()
