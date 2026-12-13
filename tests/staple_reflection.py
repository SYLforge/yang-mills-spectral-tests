"""Check a two-step staple alignment and an involutive Metropolis proposal.

Matrices are complex special unitary. The action difference is measured
before the factor 6*beta. These are finite floating-point diagnostics.
"""
import json
import numpy as np
from scipy.linalg import expm


def need(ok):
    if not ok:
        raise ArithmeticError("group reflection")


def star(a):
    return np.swapaxes(a.conj(),-2,-1)


def tangent(a):
    y = (a-star(a))/2
    return y-np.trace(y)*np.eye(len(y))/len(y)


def axis(r,n):
    a = tangent(r.normal(size=(n,n))+1j*r.normal(size=(n,n)))
    return a/np.linalg.norm(a)


def fit(h):
    F = h.mean(axis=0)
    p = h[0]
    for _ in range(2):
        p = expm(tangent(F @ star(p))) @ p
    return p


def reflect(q,h):
    p = fit(h)
    return p @ star(q) @ p


def energy(q,h):
    # Squared distance in the normalized real trace metric.
    return np.linalg.norm(q-h.mean(axis=0))**2/(2*len(q))


def run(n):
    rng = np.random.default_rng(48109+n)
    rows = []
    errors = np.zeros(6)
    for trial in range(64):
        b = [axis(rng,n) for _ in range(7)]
        g,t = [expm(1.2*axis(rng,n)) for _ in range(2)]
        line = []
        for step in (.2,.1,.05,.025,.0125):
            h = np.array([expm(step*x) for x in b[:6]])
            q = expm(step*b[6])
            p = fit(h)
            w = reflect(q,h)
            y = reflect(w,h)
            alt = reflect(g @ q @ star(t),g @ h @ star(t))
            correction = 6/step**2*(energy(w,h)-energy(q,h))
            z = np.exp(-max(correction,0))
            backward = np.exp(-max(-correction,0))
            ratio_error = abs(z-np.exp(-correction)*backward)
            deviation = np.array([np.linalg.norm(y-q),
                                  np.linalg.norm(alt-g @ w @ star(t)),
                                  abs(np.linalg.det(p)-1),
                                  np.linalg.norm(w @ star(w)-np.eye(n)),
                                  ratio_error, abs(np.linalg.det(w)-1)])
            errors = np.maximum(errors,deviation)
            J = h.mean(axis=0) @ star(p)-np.eye(n)
            dE = abs(energy(w,h)-energy(q,h))
            line.append([np.linalg.norm(J),np.linalg.norm(tangent(J)),
                         dE,abs(correction)])
        rows.append(line)
    raw = np.sqrt(np.mean(np.asarray(rows)**2,axis=0))
    exponents = np.log2(raw[:-1]/raw[1:])
    need(np.isfinite(exponents).all() and max(errors)<5e-12)
    # Skew symmetry improves both of the last two orders by one power.
    need(abs(exponents[-1]-[2,5,6,4]).max()<.025)
    return dict(n=n,cases=len(rows),errors=errors.tolist(),rms=raw.tolist(),
                last_orders=exponents[-1].tolist())


if __name__=="__main__":
    print(json.dumps(dict(status="PASS",steps=[.2,.1,.05,.025,.0125],
        columns=["normal_and_tangent","tangent","action","log_ratio"],
        errors=["involution","gauge","det_p","unitary","balance","det_trial"],
        rows=[run(n) for n in (2,3,4,6)]),indent=2,allow_nan=False))
