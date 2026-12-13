"""Replay the elongated SU(2) runs while measuring copies at several cooling depths.
The original Markov state is never cooled. Run --check before --audit or --audit-long.
"""
from argparse import ArgumentParser
from pathlib import Path
import runpy
import json
import math
import numpy as np
import cupy as cp

here = Path(__file__).resolve().parent
source = runpy.run_path(str(here/"columns.py"))
Grid, stats, require = source["Grid"], source["stats"], source["require"]
lib = runpy.run_path(str(here/"lattice.py"))
module = cp.RawModule(code="\n".join((here/f).read_text("utf-8") for f in
                                     ["heatbath.cu", "columns.cu", "column_cooling.cu"]),
                      options=("--std=c++17",))
sweep = module.get_function("cool_pass")
clover = module.get_function("clover_read")


def read(q, g):
    b = cp.empty((2, g.n, g.V), cp.float64)
    clover(((g.size+127)//128,), (128,), (q, b, *g.dims))
    temporal = b[1].reshape((g.n, g.M, -1)).sum(axis=-1)
    return cp.stack([b[0].sum(axis=-1), temporal.sum(axis=-1),
                     abs(b[1]).sum(axis=1), abs(temporal).sum(axis=-1),
                     temporal.max(axis=-1), temporal.min(axis=-1)])


def cool(q, g):
    for m in range(4):
        for parity in range(2):
            sweep(((g.size//2+127)//128,), (128,),
                  (q, *g.dims, np.int32(m), np.int32(parity)))


def inspect(g, depths):
    q = g.q.copy()
    data = []
    for j in range(max(depths)+1):
        if j in depths:
            data.append(read(q, g))
        if j < max(depths):
            cool(q, g)
    z = cp.stack(data).get()
    require(bool((np.diff(z[:, 0], axis=0) < 1.e-9).all()))
    return z


def check():
    g = Grid(4, 16, 6, 17, 870017)
    # Embed two commuting quantized fluxes, then change all site frames.
    dims = [g.L, g.L, g.L, g.M]
    coords = list(np.indices(dims[::-1])[::-1])
    angles = np.zeros([4]+dims[::-1])
    a, b = [math.tau/(dims[i]*dims[i+1]) for i in (0, 2)]
    for i, t in [(0, a), (2, b)]:
        angles[i] = -t*coords[i+1]
        angles[i+1] = t*dims[i+1]*coords[i]*(coords[i+1] == dims[i+1]-1)
    data = np.stack([np.cos(angles), np.sin(angles), 0*angles, 0*angles], axis=-1)
    z = np.array([g.V*(2-math.cos(a)-math.cos(b)), g.V*math.sin(a)*math.sin(b)/(2*math.pi**2)])
    v = lib["unit"](np.random.default_rng(9124519).normal(size=(g.n,)+tuple(dims[::-1])+(4,)))
    transformed = np.stack([lib["mul"](lib["mul"](v, data[k]),
                             lib["adj"](np.roll(v, -1, axis=4-k))) for k in range(4)])
    g.q[...] = cp.asarray(transformed.reshape(g.q.shape))
    error = float(np.max(abs(read(g.q, g).get()[:2]-z[:, None])))
    require(error < 2e-10)
    g = Grid(4, 16, 6, 17, 870019)
    g.cycle()
    old = g.q.copy()
    inspect(g, [0, 1, 4, 12])
    require(bool(cp.all(g.q == old).get()))
    return {"status": "PASS", "flux_error": error,
            "unchanged": True, "action_nonincreasing": True}


def trial(L, M, n, seed, warm, blocks, stride, repeat, additional=0):
    g = Grid(L, M, n, M, seed)
    extra = [1, 4, 16, 64]
    depths = [0, 8, 24, 64]
    times = [warm//4, warm//2, warm, warm+blocks*stride//2, warm+blocks*stride]
    if additional:
        times.extend([times[-1]+additional//2, times[-1]+additional])
    z = cp.empty((blocks, 7, n), cp.float64)
    # A later window continues the same chains on the original transition kernel.
    # No conditioning or cooling is applied to the outputs in this window.
    late = cp.empty_like(z)
    require(additional >= blocks*stride)
    snapshots = []
    for i in range(times[-1]):
        g.cycle()
        if warm <= i < warm+blocks*stride and (i-warm+1) % stride == 0:
            k = (i-warm)//stride
            z[k] = g.observe(extra if k % repeat == 0 else ())[:7]
        if i >= times[-1]-blocks*stride and (times[-1]-i-1) % stride == 0:
            late[blocks-1-(times[-1]-i-1)//stride] = g.observe()
        if (i+1) in times:
            snapshots.append(inspect(g, depths))
        if i % 32 == 31:
            cp.cuda.get_current_stream().synchronize()
    a = z.get()
    b = np.stack(snapshots)
    require(np.isfinite(b).all() and g.norm_error() < 2.e-11)
    return {"L": L, "M_and_beta": M, "n": n, "seed": seed, "warm": warm,
            "blocks": blocks, "stride": stride, "repeat": repeat, "depths": depths,
            "times": times, "by_start": stats(a), "means_per_chain": a.mean(axis=0).tolist(),
            "late_start_after": times[-1]-blocks*stride, "late_by_start": stats(late.get()),
            "late_means_per_chain": late.get().mean(axis=0).tolist(),
            "clover": b[:, :, 1].tolist(), "action": b[:, :, 0].tolist(),
            "abs_density": b[:, :, 2].tolist(), "abs_slice": b[:, :, 3].tolist(),
            "max_slice": b[:, :, 4].tolist(), "min_slice": b[:, :, 5].tolist()}


def main():
    p = ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    for option in ["check", "audit", "audit-long"]:
        group.add_argument("--"+option, action="store_true")
    args = p.parse_args()
    if args.check:
        r = check()
    elif args.audit:
        r = trial(10, 128, 24, 7104203, 1536, 256, 4, 8, 4096)
    else:
        r = trial(12, 256, 18, 7104301, 2048, 256, 6, 8, 6144)
    print(json.dumps({"status": "PASS", "diagnostic": r}, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
