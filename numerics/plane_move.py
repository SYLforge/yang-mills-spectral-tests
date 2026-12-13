"""Collective Metropolis rotation of SU(2) links on each transverse plane.

The axis is taken from a transverse winding line, then covariantly averaged.
The proposal width depends only on unchanged links. Use --check before
--compare or --long. The comparisons are diagnostics of slow modes.
"""
from argparse import ArgumentParser
import json
from pathlib import Path
import runpy
import sys
import numpy as np
import cupy as cp

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE/"periodic_loops.py"))
Box = base["Box"]
require = base["require"]
model = cp.RawModule(code=base["code"]+"\n"+(HERE/"plane_move.cu").read_text("utf-8"),
                     options=("--std=c++17",))
i32 = np.int32
kernels = {}


def kernel(name):
    if name not in kernels:
        kernels[name] = model.get_function(name)
    return kernels[name]


def launch(name, n, *args):
    kernel(name)(((n+127)//128,), (128,), args)


class Collective(Box):
    def __init__(self, L, n, beta, seed):
        super().__init__(L, n, beta, seed)
        self.A = cp.empty_like(self.q[0])
        self.B = cp.empty_like(self.A)
        self.proposal = cp.empty_like(self.A)
        self.P = L*n
        self.tiles = (L**3+127)//128
        self.pieces = cp.empty((self.P, self.tiles), cp.float64)
        self.angle = cp.empty(self.P, cp.float64)
        self.logu = cp.empty_like(self.angle)
        self.count = cp.zeros(self.P, cp.int32)
        self.lines = cp.empty((4, n, L**3), cp.float64)
        self.number = 0
        self.plane_seed = np.uint64(int(seed) ^ 0x7A2F327A1B4C9D3E)

    def axes(self, m, transverse, repeat):
        require(m != transverse and 0 <= transverse < 4 and 0 <= m < 4)
        launch("plane_initial", self.size, self.q, self.A, *self.dims, i32(transverse))
        for _ in range(repeat):
            launch("plane_average", self.size, self.q, self.A, self.B, *self.dims, i32(m))
            self.B, self.A = self.A, self.B
        kernel("plane_energy")((self.tiles, self.P), (128,),
                               (self.q, self.A, self.pieces, *self.dims, i32(m)))
        self.energy = self.pieces.sum(axis=1)

    def trial(self, m, width=None):
        if width is not None:
            self.number += 1
            launch("plane_noise", self.P, self.energy, self.angle, self.logu, *self.dims,
                   self.beta, np.float64(width), self.plane_seed, np.uint32(self.number))
        launch("plane_trial", self.size, self.q, self.A, self.angle, self.proposal,
               *self.dims, i32(m))
        kernel("plane_change")((self.tiles, self.P), (128,),
                               (self.q, self.proposal, self.pieces, *self.dims, i32(m), self.beta))
        self.ratio = self.pieces.sum(axis=1)

    def commit(self, m):
        launch("plane_accept", self.size, self.q, self.proposal, self.ratio, self.logu,
               self.count, *self.dims, i32(m))

    def move(self, sweep, steps=8, width=2.25):
        for m in range(4):
            self.axes(m, (m+1+sweep % 3) % 4, steps)
            self.trial(m, width)
            self.commit(m)

    def line_loss(self):
        launch("line_measure", self.lines.size, self.q, self.lines, *self.dims)
        return self.lines.mean(axis=(0, 2))


def check_move(L):
    d = Collective(L, 6, 63., 6100002115+L)
    for j in range(5):
        d.sweep()
    max_action, max_reversal, max_symmetry, max_axis, max_commit = 0., 0., 0., 0., 0.
    for m in range(4):
        for shift in (1, 2, 3):
            trans = (m+shift) % 4
            d.axes(m, trans, 7)
            oldv = d.A.copy()
            oldenergy = d.energy.copy()
            d.trial(m, 2.25)
            old = d.q[m].copy()
            new = d.proposal.copy()
            change = d.ratio.copy()
            logu = d.logu.copy()
            val0 = d.read()[0, 0].copy()
            d.q[m] = d.proposal
            val1 = d.read()[0, 0]
            action = change.reshape(d.n, L).sum(axis=1)-6*d.V*d.beta*(val0-val1)
            max_action = max(max_action, float(abs(action).max().get()))
            d.axes(m, trans, 7)
            err = cp.maximum(abs(oldenergy-d.energy).max(), abs(oldv-d.A).max())
            max_axis = max(max_axis, float(err.get()))
            d.angle *= -1
            d.trial(m)
            max_symmetry = max(max_symmetry, float(abs(d.ratio+change).max().get()))
            max_reversal = max(max_reversal, float(abs(d.proposal-old).max().get()))
            d.q[m] = old
            d.proposal = new
            d.ratio = change
            d.commit(m)
            mask = (logu < change).reshape(d.n, L)
            sel = mask[:, cp.arange(d.V)//L**m % L]
            max_commit = max(max_commit, float(abs(d.q[m]-cp.where(sel[..., None], new, old)).max().get()))
            val2 = d.read()[0, 0]
            achieved = (change.reshape(d.n, L)*mask).sum(axis=1)
            max_action = max(max_action, float(abs(achieved-6*d.V*d.beta*(val0-val2)).max().get()))
    mat = base["to_matrix"](d.q.get()).reshape(4, d.n, L, L, L, L, 2, 2)
    winding = []
    for m in range(4):
        a = np.moveaxis(mat[m], 4-m, 0)
        h = np.eye(2)
        for x in a:
            h = h @ x
        winding.append((1-abs(np.trace(h, axis1=-2, axis2=-1).real)/2).mean(axis=(1, 2, 3)))
    line = float(abs(np.mean(winding, axis=0)-d.line_loss().get()).max())
    require(max_action < 2.e-8 and max_symmetry < 1.e-9 and max_reversal < 1.e-12 and
            max_axis == max_commit == 0 and line < 1.e-12)
    return {"L": L, "log_ratio": max_action, "inverse_ratio": max_symmetry,
            "reversal": max_reversal, "axis_or_width": max_axis, "mask": max_commit,
            "winding": line}


def compare(L, n, beta, seed, warm, blocks, every, smooth, frequency=1):
    d = Collective(L, n, beta, seed)
    data = cp.empty((blocks, len(d.shapes)+1, n), cp.float64)
    for j in range(warm+blocks*every):
        d.sweep()
        for _ in range(3):
            d.sweep(True)
        if frequency and j % frequency == 0:
            d.move(j//frequency, steps=smooth)
        if j >= warm and (j-warm+1) % every == 0:
            at = (j-warm)//every
            data[at, :-1] = beta*d.read()[0]
            data[at, -1] = d.line_loss()
        if j % 64 == 63:
            cp.cuda.get_current_stream().synchronize()
    accept = float(d.count.mean().get())/d.number if d.number else 0.
    require(d.norm_error() < 1.e-11 and (not frequency or .1 < accept < .95))
    stats = {}
    status = data.get()
    require(np.isfinite(status).all())
    for name, sample in zip(["identity", "flat", "haar"], np.split(status, 3, axis=2)):
        means = sample.mean(axis=0)
        delta = sample[blocks//2:].mean(axis=0)-sample[:blocks//2].mean(axis=0)
        stats[name] = {"mean": means.mean(axis=1).tolist(),
                       "se": (means.std(axis=1, ddof=1)/np.sqrt(n//3)).tolist(),
                       "late_minus_early_z": (delta.mean(axis=1)*np.sqrt(n//3)
                                              /delta.std(axis=1, ddof=1)).tolist()}
    return {"side": L, "chains": n, "beta": beta, "seed": seed, "warm": warm,
            "blocks": blocks, "stride": every, "reflections": 3, "loops": d.shapes,
            "last_column": "mean 1 - absolute normalized trace of winding",
            "smoothing": smooth, "collective_every": frequency,
            "accept": accept, "by_start": stats}


def main():
    p = ArgumentParser(description=__doc__)
    opts = p.add_mutually_exclusive_group(required=True)
    for key in ["check", "quick", "compare", "long"]:
        opts.add_argument("--"+key, action="store_true")
    args = p.parse_args()
    if args.check:
        result = {"controls": [check_move(L) for L in [4, 6, 8]]}
    else:
        if args.quick:
            schedule = [(8, 12, 256, 210044777, 32, 32, 2, 8)]
        elif args.compare:
            schedule = [(8, 48, 256, 75004290, 1024, 384, 4, 8, f) for f in [0, 1]]
            schedule += [(16, 24, 1024, 75004291, 1280, 384, 4, 8, f) for f in [0, 1]]
        else:
            schedule = [(8, 96, 256, 75004300, 3072, 768, 4, 12, 1),
                        (16, 36, 1024, 75004301, 4096, 1024, 4, 12, 1)]
        rows = []
        for spec in schedule:
            rows.append(compare(*spec))
            print("finished", spec, file=sys.stderr, flush=True)
        result = {"rows": rows}
    print(json.dumps({"status": "PASS", **result}, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
