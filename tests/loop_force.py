"""Check local gauge frames and cochain formulas in the perimeter estimate.

The cochain identities use exact integers. The local Lie-group test uses
deterministic matrix arrays, including a negative control for inversion.
These are identity tests, not Wilson-distributed samples.
"""
from itertools import combinations, product
import json
import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("force check failed")


def differential(f):
    k = len(next(iter(f)))
    out = {}
    for face in combinations(range(4), k+1):
        out[face] = sum((-1)**j*(np.roll(f[face[:j]+face[j+1:]], -1, axis=i)
                                 -f[face[:j]+face[j+1:]]) for j, i in enumerate(face))
    return out


def adjoint(f):
    k = len(next(iter(f)))
    out = {}
    for face in combinations(range(4), k-1):
        a = 0
        for i in range(4):
            if i not in face:
                source = tuple(sorted(face+(i,)))
                a = a+(-1)**source.index(i)*(np.roll(f[source], 1, axis=i)-f[source])
        out[face] = a
    return out


def check_forms(rng):
    total = 0
    for L in [4, 5, 8, 12]:
        r = {pair: rng.integers(-100, 101, (L,)*4, dtype=np.int64)
             for pair in combinations(range(4), 2)}
        a, b = differential(adjoint(r)), adjoint(differential(r))
        for face, v in r.items():
            lap = sum(2*v-np.roll(v, 1, axis=i)-np.roll(v, -1, axis=i)
                      for i in range(4))
            require(np.array_equal(lap, a[face]+b[face]))
            total += v.size
        require(not np.any(differential(differential(r))[0, 1, 2, 3]))
        require(not np.any(adjoint(adjoint(r))[()]))
        rect = {pair: np.zeros_like(v) for pair, v in r.items()}
        rect[0, 2][:L-2, 0, :L-1, 0] = 1
        c = adjoint(rect)
        require(sum(int(abs(v).sum()) for v in c.values()) == 2*(L-2+L-1))
        require(not np.any(adjoint(c)[()]))
    return total


def star(x):
    return np.swapaxes(x.conjugate(), -1, -2)


def lie(rng, n, shape):
    a = rng.standard_normal(shape+(n, n))+1j*rng.standard_normal(shape+(n, n))
    a = (a-star(a))/4
    return a-np.trace(a, axis1=-2, axis2=-1)[..., None, None]*np.eye(n)/n


def exp(x):
    lam, U = np.linalg.eigh(-1j*x)
    return (U*np.exp(1j*lam)[..., None, :]) @ star(U)


def check_frame(n, rng):
    L = 4
    sizes = (L,)*4
    points = list(product(range(L), repeat=4))
    index = {x: i for i, x in enumerate(points)}
    E = np.array([[index[tuple((b+(i == j)) % L for j, b in enumerate(x))]
                   for i in range(4)] for x in points])
    # Parent in the increasing-coordinate walk is one step back on the
    # last nonzero coordinate. The lexicographic order is triangular.
    parents = []
    for x in points[1:]:
        i = max(j for j in range(4) if x[j])
        y = list(x)
        y[i] -= 1
        parents.append((index[tuple(y)], i))
    require(all(b < k and E[b, j] == k for k, (b, j) in enumerate(parents, 1)))

    def frame(U):
        Q = np.zeros((len(points), n, n), complex)
        Q[0] = np.eye(n)
        for k, (b, j) in enumerate(parents, 1):
            Q[k] = Q[b] @ U[b, j]
        return Q

    def in_frame(U):
        Q = frame(U)
        return Q[:, None] @ U @ star(Q[E])

    def shift(U, R):
        Q = frame(U)
        return star(Q[:, None]) @ R @ Q[:, None] @ U

    def inverse(V, R):
        Q = np.zeros((len(points), n, n), complex)
        Q[0] = np.eye(n)
        for k, (b, j) in enumerate(parents, 1):
            Q[k] = star(R[b, j]) @ Q[b] @ V[b, j]
        return star(Q[:, None]) @ star(R) @ Q[:, None] @ V

    def faces(U):
        return {(a, b): U[:, a] @ U[E[:, a], b] @ star(U[E[:, b], a]) @ star(U[:, b])
                for a, b in combinations(range(4), 2)}

    def action(U):
        return sum(float(np.sum(abs(f-np.eye(n))**2)) for f in faces(U).values())/(2*n)

    gauge = exp(lie(rng, n, (L**4,)))
    raw = lie(rng, n, (L**4, 4))
    slopes = lie(rng, n, (L**4, 4))
    step = exp(.13*slopes)
    U = gauge[:, None] @ exp(.23*raw) @ star(gauge[E])
    V = shift(U, step)
    correct = np.max(abs(inverse(V, step)-U))
    wrong = np.max(abs(shift(V, star(step))-U))
    require(correct < 1.e-11 and wrong > .001)
    require(abs(action(V)-action(step @ in_frame(U))) < 2.e-10)
    G = in_frame(U)
    eps = 1/2048
    R = exp(eps*slopes)
    first = (action(shift(U, R))-action(shift(U, star(R))))/(2*eps)
    second = (action(shift(U, R))+action(shift(U, star(R)))-2*action(U))/eps**2
    a1 = 0.
    a2 = 0.
    for i, j in combinations(range(4), 2):
        factors = []
        for x, d, rev in [(np.arange(L**4), i, False), (E[:, i], j, False),
                          (E[:, j], i, True), (np.arange(L**4), j, True)]:
            z = G[x, d]
            dz = slopes[x, d] @ z
            ddz = slopes[x, d] @ dz
            factors.append(tuple(star(v) if rev else v for v in (z, dz, ddz)))
        p, dp, ddp = np.eye(n), np.zeros((n, n)), np.zeros((n, n))
        for z, dz, ddz in factors:
            ddp, dp, p = (ddp @ z+2*dp @ dz+p @ ddz, dp @ z+p @ dz, p @ z)
        a1 += np.vdot(p-np.eye(n), dp).real/n
        a2 += (np.vdot(dp, dp).real+np.vdot(p-np.eye(n), ddp).real)/n
    require(abs(first-a1) < .0001 and abs(second-a2) < .01)
    cubes = []
    for step in [1/64, 1/128, 1/256]:
        U = gauge[:, None] @ exp(step*raw) @ star(gauge[E])
        F = {ij: (z-star(z)).reshape(sizes+(n, n))/2 for ij, z in faces(in_frame(U)).items()}
        dF = differential(F)
        cubes.append(max(float(np.max(abs(x))) for x in dF.values()))
    require(all(3.7 < a/b < 4.3 for a, b in zip(cubes, cubes[1:])))
    return {"N": n, "inverse_error": float(correct), "reversed_shift_error": float(wrong),
            "first_derivative_error": float(abs(first-a1)),
            "second_derivative_error": float(abs(second-a2)), "cube_residuals": cubes}


def main():
    rng = np.random.default_rng(1938)
    print(json.dumps({"status": "PASS", "integer_components": check_forms(rng),
                      "frames": [check_frame(n, rng) for n in [2, 3, 4]]}, indent=2))


if __name__ == "__main__":
    main()
