"""Weak-coupling SU(2) diagnostic on symmetric periodic lattices.

Use --check for CPU/GPU comparisons, --scan for the table, --quick
for a small run or --repeat for fresh longer controls selected after the
scan. Each chain has a separate Philox stream. The three start
classes are reported separately, including random initial states.
"""
from argparse import ArgumentParser
from itertools import combinations
import json
import math
from pathlib import Path
import runpy
import sys
import numpy as np
import cupy as cp

HERE = Path(__file__).resolve().parent
to_matrix = runpy.run_path(str(HERE/"lattice.py"))["matrix"]
code = "\n".join((HERE/f).read_text("utf-8") for f in ["heatbath.cu", "periodic_loops.cu"])
module = cp.RawModule(code=code, options=("--std=c++17",))
i32 = np.int32
FUNCTIONS = {}
SHAPES = [(1, 1), (1, 2), (2, 2), (2, 3), (4, 4), (4, 8), (8, 8)]


def require(ok):
    if not ok:
        raise ArithmeticError("periodic lattice check failed")


def run(name, count, *args):
    if name not in FUNCTIONS:
        FUNCTIONS[name] = module.get_function(name)
    FUNCTIONS[name](((count+127)//128,), (128,), args)


class Box:
    def __init__(self, L, n, beta, seed, all_sizes=False):
        require(L % 2 == 0 and L >= 4 and n % 3 == 0)
        self.L, self.n, self.V = L, n, L**4
        self.size = n*self.V
        self.step = 0
        self.beta = np.float64(beta)
        self.seed = np.uint64(seed)
        self.shapes = [(a, b) for a, b in SHAPES if b <= (L if all_sizes else L//2)]
        self.shape_data = cp.asarray(self.shapes, dtype=cp.int32)
        require(2*len(self.shapes)*self.size < 2**30)
        require((128+16*len(self.shapes))*self.size < .55*cp.cuda.runtime.memGetInfo()[0])
        self.q = cp.empty((4, n, self.V, 4), dtype=cp.float64)
        self.data = cp.empty((2, len(self.shapes), n, self.V), dtype=cp.float64)
        self.dims = (i32(L), i32(n))
        run("flat_start", 4*self.size, self.q, *self.dims, self.seed)

    def sweep(self, micro=False):
        self.step += 1
        for i in range(4):
            for k in range(2):
                run("flat_step", self.size//2, self.q, *self.dims, self.beta,
                    i32(i), i32(k), i32(micro), self.seed, np.uint32(self.step))

    def read(self):
        run("rectangles", len(self.shapes)*self.size, self.q, self.data, self.shape_data,
            *self.dims, i32(len(self.shapes)))
        return self.data.mean(axis=3)

    def norm_error(self):
        return float(cp.max(abs((self.q**2).sum(axis=3)-1)).get())


def matrix_reference(box):
    """Independent complex matrix plaquette paths with NumPy rolls."""
    L = box.L
    U = to_matrix(box.q.get()).reshape((4, box.n, L, L, L, L, 2, 2))

    def shift(a, mu, j):
        return np.roll(a, -j, axis=4-mu)

    def star(a):
        return np.swapaxes(a.conj(), -1, -2)

    def straight(i, length):
        a = U[i]
        for j in range(1, length):
            a = a @ shift(U[i], i, j)
        return a

    field = np.zeros_like(U)
    for i in range(4):
        for j in range(4):
            if i != j:
                field[i] += U[j] @ shift(U[i], j, 1) @ star(shift(U[j], i, 1))
                field[i] += shift(star(U[j]) @ U[i] @ shift(U[j], i, 1), j, -1)
    raw = cp.empty_like(box.q)
    run("flat_field", box.size*4, box.q, raw, *box.dims)
    field_error = float(abs(field-to_matrix(raw.get()).reshape(U.shape)).max())
    all_loops = []
    for l, t in box.shapes:
        values = []
        for i, j in combinations(range(4), 2):
            a, b = straight(i, l), straight(j, t)
            H = a @ shift(b, i, l) @ star(shift(a, j, t)) @ star(b)
            values.append(1-np.trace(H, axis1=-2, axis2=-1).real/2)
        a = np.stack(values, axis=1)
        all_loops.append([x.reshape(box.n, -1).mean(axis=1) for x in [a, a*a]])
    measurement_error = float(np.max(abs(np.array(all_loops).transpose(1, 0, 2)-box.read().get())))
    require(max(field_error, measurement_error) < 4.e-12)
    return [field_error, measurement_error]


def tests():
    from scipy.special import ive
    c = Box(4, 6, 90., 2026110977, True)
    e1 = matrix_reference(c)
    for _ in range(9):
        c.sweep()
    e2 = matrix_reference(c)
    old = c.read().get()[0, 0]
    c.sweep(True)
    micro = float(abs(c.read().get()[0, 0]-old).max())
    e3 = matrix_reference(c)
    require(micro < 1.e-12 and c.norm_error() < 1.e-12)
    # Direct one-link checks at fields comparable to the weak-coupling run.
    x = np.array([96., 384., 1536.])
    n = 2**19
    samples = cp.empty((len(x), n, 4), cp.float64)
    run("density_samples", len(x)*n, cp.asarray(x), samples, i32(len(x)), i32(n),
        np.uint64(1834161739))
    u = 1-samples[:, :, 0].get()
    expected = 1-ive(2, x)/ive(1, x)
    z = float(np.max(abs(u.mean(axis=1)-expected)/(u.std(axis=1)/math.sqrt(n))))
    require(z < 6)
    return {"staple_and_rectangle_errors": [e1, e2, e3],
            "microcanonical_error": micro, "conditional_draws": len(x)*n,
            "max_mean_z": z, "norm_error": c.norm_error()}


def ensemble(L, n, beta, seed, warm, blocks, stride, micro):
    state = Box(L, n, beta, seed)
    data = cp.empty((blocks, 2, len(state.shapes), n), dtype=cp.float64)
    for j in range(warm+blocks*stride):
        state.sweep()
        for _ in range(micro):
            state.sweep(True)
        if j >= warm and (j-warm+1) % stride == 0:
            data[(j-warm)//stride] = state.read()
        if j % 128 == 127:
            cp.cuda.get_current_stream().synchronize()
    D = data.get()
    D[:, 0] *= beta
    D[:, 1] *= beta**2
    require(state.norm_error() < 1.e-11 and np.isfinite(D).all())
    result = {}
    for name, z in zip(("identity", "flat", "haar"), np.split(D, 3, axis=3)):
        means = z.mean(axis=0)
        mu = means[0].mean(axis=-1)
        se = means[0].std(axis=-1, ddof=1)/np.sqrt(n//3)
        ratio = means[1].mean(axis=-1)/mu**2
        early = z[:blocks//2, 0].mean(axis=0)
        late = z[blocks//2:, 0].mean(axis=0)
        trend = (late-early).mean(axis=1)/((late-early).std(axis=1, ddof=1)/np.sqrt(n//3))
        result[name] = {"mean": mu.tolist(), "se": se.tolist(),
                        "second_ratio": ratio.tolist(), "late_minus_early_z": trend.tolist()}
    return {"side": L, "chains": n, "beta": beta, "seed": seed, "warm": warm,
            "blocks": blocks, "stride": stride, "reflections": micro,
            "loops": state.shapes, "by_start": result}


def main():
    parser = ArgumentParser(description=__doc__)
    arg = parser.add_mutually_exclusive_group(required=True)
    for key in ("check", "quick", "scan", "repeat"):
        arg.add_argument("--"+key, action="store_true")
    args = parser.parse_args()
    if args.check:
        result = {"controls": tests()}
    else:
        rows = []
        schedule = ([(8, 12, 64, 1907848, 80, 40, 2, 2)] if args.quick else
                    [(L, n, b, 430005112+1000*L+b, 640, 256, 4, 3)
                     for L, n in [(8, 48), (12, 24), (16, 24)] for b in [16, 64, 256]])
        if args.repeat:
            schedule = [(8, 96, 256, 8907040001, 4096, 1024, 6, 4),
                        (16, 48, 256, 8907040002, 2048, 512, 4, 3),
                        (16, 36, 1024, 8907040003, 2048, 384, 4, 3)]
        for spec in schedule:
            rows.append(ensemble(*spec))
            print("finished", spec, file=sys.stderr, flush=True)
        result = {"rows": rows}
    print(json.dumps({"status": "PASS", **result}, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
