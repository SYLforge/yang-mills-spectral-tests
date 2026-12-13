"""Real-space Wilson curl and quotient metric, independent of momentum counts.

A finite floating-point diagnostic, with SU(2) and a non-toral SO(3) triple.
Use Python 3.12 and NumPy. No observed residual is used as a proof bound.
"""
import os
for backend in ["OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"]:
    os.environ[backend] = "1"
import itertools
import json
import math
import numpy as np


def require(flag):
    if not flag:
        raise ArithmeticError("periodic curl diagnostic failed")


def cross(v):
    x, y, z = v
    return np.array([[0., -z, y], [z, 0., -x], [-y, x, 0.]])


def rotate(v):
    a = np.linalg.norm(v)
    X = cross(v)
    if a == 0:
        return np.eye(3)
    return np.eye(3)+math.sin(a)/a*X+2*(math.sin(a/2)/a)**2*(X @ X)


def arrays(L, hol, exceptional=False, randomize=False):
    sites = list(itertools.product(range(L), repeat=3))
    lookup = {x: n for n, x in enumerate(sites)}
    V = len(sites)
    gauges = [rotate([math.cos(7*i), math.sin(i), math.cos(2*i)])
              if randomize else np.eye(3) for i in range(V)]
    S = np.zeros((3, 3*V, 3*V))
    for n, x in enumerate(sites):
        for i in range(3):
            y = list(x)
            y[i] = (x[i]+1) % L
            m = lookup[tuple(y)]
            if exceptional:
                # Three pi rotations about distinct axes commute in SO(3).
                R = np.eye(3)
                if y[i] == 0:
                    R = np.diag([1 if j == i else -1 for j in range(3)])
            else:
                R = rotate([0, 0, hol[i]/L])
            S[i, 3*n:3*n+3, 3*m:3*m+3] = gauges[n] @ R @ gauges[m].T
    A, B, C = S-np.eye(3*V)[None]
    zero = np.zeros_like(A)
    curl = np.block([[-B, A, zero], [-C, zero, A], [zero, -C, B]])
    # The base point is the first site.
    vertical = np.vstack([A, B, C])[:, 3:]
    require(np.max(np.abs(curl @ vertical)) < 1.e-13)
    return curl, vertical


def mode_check(L, phases, exceptional, randomize):
    curl, vertical = arrays(L, phases, exceptional, randomize)
    W = np.linalg.qr(vertical, mode="complete")[0][:, vertical.shape[1]:]
    vals = np.linalg.eigvalsh((curl @ W).T @ (curl @ W))
    target = []
    if exceptional:
        colors = [np.array([0 if i == j else math.pi for i in range(3)])
                  for j in range(3)]
    else:
        colors = [np.zeros(3), np.array(phases), -np.array(phases)]
    for phase in colors:
        for k in itertools.product(range(L), repeat=3):
            w2 = np.sum(4*np.sin((2*math.pi*np.array(k)+phase)/(2*L))**2)
            if w2 > 1.e-16:
                target.extend([w2, w2])
    expected = np.array(sorted([0.]*(len(vals)-len(target))+target))
    require(len(expected) == len(vals) == 3*(2*L**3+1))
    err = np.max(np.abs(vals-expected))
    require(err < 3.e-12)
    return {"side": L, "exceptional": exceptional, "changed_frame": randomize,
            "angles": phases, "counts": [len(vals)-len(target), len(target)],
            "max_error": float(err)}


def metric_test(L):
    # The linearization of the exponential chart left-translates the
    # increments in the sense delta U U^{-1}. For a constant background this
    # differential is the integrated adjoint rotation, separately per link.
    _, D0 = arrays(L, [0., 0., 0.])
    const = np.kron(np.eye(3), np.tile(np.eye(3), (L**3, 1)) / L**1.5)
    complement = np.column_stack((D0, const))
    fast = np.linalg.qr(complement, mode="complete")[0][:, complement.shape[1]:]
    chart = np.column_stack((const, fast))

    def calc(t):
        curl, vertical = arrays(L, [2*t, 0., 0.])
        chart_diff = chart.copy()
        if t:
            a = 2*t/L
            J = np.array([[math.sin(a)/a, -2*math.sin(a/2)**2/a, 0],
                          [2*math.sin(a/2)**2/a, math.sin(a)/a, 0], [0, 0, 1]])
            chart_diff[:3*L**3] = np.kron(np.eye(L**3), J) @ chart[:3*L**3]
        base = np.linalg.qr(vertical)[0]
        horizontal = chart_diff-base @ (base.T @ chart_diff)
        metric = horizontal.T @ horizontal
        D = (curl @ chart_diff).T @ (curl @ chart_diff)
        require(np.max(np.abs(D[:9, 9:])) < 2.e-13)
        R = np.linalg.cholesky(D[9:, 9:])
        fast_sq = R.T @ np.linalg.inv(metric)[9:, 9:] @ R
        frequencies = np.linalg.eigvalsh(fast_sq)
        require(frequencies.min() > 0.1)
        fitted = np.arcsinh(np.sqrt(frequencies)/2).sum()
        wrong = np.arcsinh(np.sqrt(np.linalg.eigvalsh(D[9:, 9:]))/2).sum()
        return fitted, wrong

    base = calc(0.)
    b = {2: .00127291951598395, 3: -.0606260315011081, 4: -.10234637359188557}[L]
    # One-axis holonomy exp(i t sigma_3) has two adjoint phases +-2t.
    recovered = []
    for t in [.025, .0125]:
        result = calc(t)
        recovered.append([(x-y)*L/(8*t*t) for x, y in zip(result, base)])
    fine = (4*recovered[1][0]-recovered[0][0])/3
    control = (4*recovered[1][1]-recovered[0][1])/3
    require(abs(fine-b) < 4.e-7 and abs(control-b) > .01)
    return {"side": L, "metric_coefficient": float(fine),
            "flat_metric_control": float(control), "reference": b}


def main():
    checks = []
    for L in [2, 3, 4]:
        for exceptional, phi in [(False, [0., 0., 0.]), (False, [.8, -1.2, .37]),
                                 (True, None)]:
            for randomize in [False, True]:
                checks.append(mode_check(L, phi, exceptional, randomize))
    metric = [metric_test(L) for L in [2, 3, 4]]
    print(json.dumps({"status": "PASS", "metric": metric, "curl": checks}, indent=2))


if __name__ == "__main__":
    main()
