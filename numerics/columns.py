"""Elongated SU(2) tori. Adjacent lines, overlap, two observation times,
and a temporal-only resampling diagnostic. Output is separated by start.
"""
from argparse import ArgumentParser
import json
import math
from pathlib import Path
import runpy

import numpy as np
import cupy as cp

here = Path(__file__).resolve().parent
to_matrix = runpy.run_path(str(here/"lattice.py"))["matrix"]
module = cp.RawModule(code="\n".join((here/f).read_text("utf-8") for f in
                                     ["heatbath.cu", "columns.cu"]), options=("--std=c++17",))
kernels = {}
i32 = np.int32


def require(ok):
    if not ok:
        raise ValueError("column check failed")


def run(name, n, *args):
    if name not in kernels:
        kernels[name] = module.get_function(name)
    kernels[name](((n+127)//128,), (128,), args)


class Grid:
    def __init__(self, L, M, n, beta, seed):
        self.L, self.M, self.n = L, M, n
        self.V = L**3*M
        self.size = n*self.V
        require(L >= 4 and L % 2 == 0 and M >= 4 and M & (M-1) == 0)
        require(n >= 6 and n % 3 == 0 and self.size*4 < 2**30)
        require(640*self.size < .7*cp.cuda.runtime.memGetInfo()[0])
        self.dims = i32(L), i32(M), i32(n)
        self.beta = np.float64(beta)
        self.seed, self.step = np.uint64(seed), 0
        self.q = cp.empty((4, n, self.V, 4), cp.float64)
        self.ab = cp.empty_like(self.q[:2])
        run("column_begin", self.size*4, self.q, *self.dims, self.seed)

    def sweep(self, micro=False, time_only=False):
        self.step += 1
        for m in ([3] if time_only else range(4)):
            for parity in range(2):
                run("column_move", self.size//2, self.q, *self.dims, self.beta,
                    i32(m), i32(parity), i32(micro), self.seed, np.uint32(self.step))

    def cycle(self, time_only=False):
        self.sweep(False, time_only)
        self.sweep(True, time_only)
        self.sweep(True, time_only)

    def lines(self, k):
        a = self.q[3]
        j = 1
        pos = 0
        while j < k:
            run("column_double", self.size, a, self.ab[pos], *self.dims, i32(j))
            a = self.ab[pos]
            pos ^= 1
            j *= 2
        require(j == k)
        out = cp.empty_like(self.q[:2])
        run("columns_read", self.size*2, self.q, a, out, *self.dims, i32(k))
        return out

    def observe(self, extra=()):
        def avg(x):
            return x.mean(axis=-1)
        f = self.lines(1)[0, :, :, 0]
        half = self.lines(self.M//2)[0, :, :, 0]
        both = self.lines(self.M)
        p, m = both[0, :, :, 0], both[1, :, :, 0]
        ans = [self.beta*avg(1-f), avg(half), avg(p), avg(p*p), avg(p*m),
               avg(half*m), avg(cp.sum(both[0]*both[1], axis=-1))]
        if extra:
            # Restore original temporal links after these auxiliary transitions.
            backup = self.q[3].copy()
            for j in range(1, max(extra)+1):
                self.cycle(time_only=True)
                if j in extra:
                    changed = self.lines(self.M)[0]
                    ans.append(avg(cp.sum(both[0]*changed, axis=-1)))
            self.q[3] = backup
        return cp.stack(ans)

    def norm_error(self):
        return float(abs((self.q*self.q).sum(axis=-1)-1).max().get())


def reference(g):
    L, M, n = g.L, g.M, g.n
    u = to_matrix(g.q.get()).reshape((4, n, M, L, L, L, 2, 2))
    def shift(a, m, k=1):
        return np.roll(a, -k, axis=4-m)
    def star(a):
        return np.swapaxes(a.conj(), -1, -2)
    b = np.zeros_like(u)
    for i in range(4):
        for j in range(4):
            if i != j:
                b[i] += u[j] @ shift(u[i], j) @ star(shift(u[j], i))
                b[i] += shift(star(u[j]) @ u[i] @ shift(u[j], i), j, -1)
    temp = cp.empty_like(g.q)
    run("column_force", 4*g.size, g.q, temp, *g.dims)
    field_error = float(abs(to_matrix(temp.get()).reshape(u.shape)-b).max())
    err = 0.
    line = u[3]
    for k in range(1, M+1):
        if k > 1:
            line = line @ shift(u[3], 3, k-1)
        if k & (k-1) == 0:
            h = to_matrix(g.lines(k).get()).reshape((2, n, M, L, L, L, 2, 2))
            for negative in [0, 1]:
                side = star(shift(u[0], 0, -1)) if negative else u[0]
                y = side @ shift(line, 0, 1-2*negative) @ star(shift(side, 3, k)) @ star(line)
                err = max(err, float(abs(h[negative]-y).max()))
    return field_error, err


def check():
    g = Grid(4, 16, 6, 27., 530917)
    rows = [reference(g)]
    for _ in range(6):
        g.cycle()
    rows.append(reference(g))
    before = g.q.copy()
    a = g.observe([1, 4])
    require(bool(cp.all(g.q == before).get()) and float(a[7:].max().get()) < 1)
    g.sweep(True)
    rows.append(reference(g))
    require(np.max(rows) < 2e-11 and g.norm_error() < 2e-12)
    return {"field_and_matrix_errors": rows, "restored": True, "status": "PASS"}

def stats(z):
    by_start = {}
    for tag, a in zip(["identity", "commuting", "haar"], np.split(z, 3, axis=2)):
        n = a.shape[2]
        b = a.shape[0]//2
        per_chain = a.mean(axis=0)
        delta = a[b:].mean(axis=0)-a[:b].mean(axis=0)
        by_start[tag] = {"mean": per_chain.mean(axis=1).tolist(),
                         "se": (per_chain.std(axis=1, ddof=1)/math.sqrt(n)).tolist(),
                         "late_minus_early_z": (math.sqrt(n)*delta.mean(axis=1)/
                                                delta.std(axis=1, ddof=1)).tolist()}
    return by_start


def sample(L, M, n, seed, warm, blocks, stride, repeat):
    g = Grid(L, M, n, M, seed)
    extra = [1, 4, 16, 64]
    z = cp.empty((blocks, 7, n), cp.float64)
    corr = cp.empty((blocks//repeat, len(extra), n), cp.float64)
    require(blocks % (2*repeat) == 0)
    for i in range(warm+blocks*stride):
        g.cycle()
        if i >= warm and (i-warm+1) % stride == 0:
            k = (i-warm)//stride
            if k % repeat == 0:
                view = g.observe(extra)
                z[k] = view[:7]
                corr[k//repeat] = view[7:]
            else:
                z[k] = g.observe()
        if i % 32 == 31:
            cp.cuda.get_current_stream().synchronize()
    a, b = z.get(), corr.get()
    require(g.norm_error() < 2e-11 and np.isfinite(a).all() and np.isfinite(b).all())
    return {"L": L, "M_and_beta": M, "n": n, "seed": seed, "warm": warm,
            "blocks": blocks, "stride": stride, "repeat": repeat, "by_start": stats(a),
            "conditional_steps": extra, "conditional_dot": stats(b)}


def main():
    p = ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    for name in ["check", "quick", "series", "long"]:
        group.add_argument("--"+name, action="store_true")
    args = p.parse_args()
    if args.check:
        print(json.dumps(check(), indent=2))
        return
    if args.quick:
        schedule = [(6, 32, 12, 7104111, 64, 32, 2, 8)]
    elif args.series:
        schedule = [(6, 32, 36, 7104201, 768, 256, 4, 8),
                    (8, 64, 36, 7104202, 1024, 256, 4, 8),
                    (10, 128, 24, 7104203, 1536, 256, 4, 8)]
    else:
        schedule = [(12, 256, 18, 7104301, 2048, 256, 6, 8)]
    fields = ["beta_plaquette_loss", "half", "unit", "unit_squared", "opposite_unit",
              "opposite_half_unit", "width_two"]
    rows = [sample(*params) for params in schedule]
    print(json.dumps({"status": "PASS", "fields": fields, "rows": rows},
                     indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
