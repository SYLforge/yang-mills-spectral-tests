"""Haar reference statistic for the proposed coarse-grid detection profile.

These are independent link draws on open grids, never a fine Wilson simulation.
The finite-volume denominator uses the single-face factor and the leading cube term.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import math
import runpy

import numpy as np
import cupy as cp

here = Path(__file__).resolve().parent
mat = runpy.run_path(str(here/"lattice.py"))["matrix"]
mcode = (here/"heatbath.cu").read_text(encoding="utf-8")+r"""
extern "C" __global__ void prior(Q *out, int V, int n, int offset, U64 seed) {
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i>=4*n*V) return;
    int axis=i/(n*V);
    Draws r(seed,(i%V)+axis*V,offset+(i/V)%n,0);
    out[i]=haar(r);
}
extern "C" __global__ void signal(const Q *q, Real *out, int l, int V, int n) {
    int id=blockIdx.x*blockDim.x+threadIdx.x, x=id%V;
    if(id>=n*V) return;
    Real result=0.;
    int s[4]={1,l,l*l,l*l*l};
    for(int a=0;a<4;a++) if((x/s[a])%l!=l-1) {
        const Q *p=q+a*n*V;
        for(int b=a+1;b<4;b++) if((x/s[b])%l!=l-1) {
            const Q *h=q+b*n*V;
            result+=4.*dot(prod(p[id],h[id+s[a]]),prod(h[id],p[id+s[b]]));
        }
    }
    out[id]=result;
}
"""
module = cp.RawModule(code=mcode, options=("--std=c++17",))
start = module.get_function("prior")
signal = module.get_function("signal")


def draw(m, n, offset, seed, reference=False):
    l = m+1
    v = l**4
    if v*n*4 >= 2**30:
        raise ValueError("index range")
    q = cp.empty((4, n, v, 4), dtype=cp.float64)
    ans = cp.empty((n, v), dtype=cp.float64)
    args = (np.int32(v), np.int32(n))
    start(((v*n*4+127)//128,), (128,), (q, *args, np.int32(offset), np.uint64(seed)))
    signal(((v*n+127)//128,), (128,), (q, ans, np.int32(l), *args))
    if not reference:
        return ans.sum(axis=1).get()
    u = mat(q.get()).reshape((4, n, l, l, l, l, 2, 2))
    a = np.zeros((n, l, l, l, l))
    for i in range(4):
        for j in range(i+1, 4):
            t = [slice(None)]*5
            t[4-i] = t[4-j] = slice(0, -1)
            f = u[i] @ np.roll(u[j], -1, axis=4-i)
            g = u[j] @ np.roll(u[i], -1, axis=4-j)
            h = f @ np.swapaxes(g.conj(), -1, -2)
            a[tuple(t)] += 2*np.trace(h, axis1=-2, axis2=-1)[tuple(t)].real
    return float(abs(a.reshape(n, v)-ans.get()).max())


def log_one_face(w):
    # E_H exp(4 w Re(q)). At most 0.34 in w for this experiment.
    return math.log1p(math.fsum((4*w*w)**k/(math.factorial(k)*math.factorial(k+1))
                               for k in range(1, 32)))


def sample(m, n, seed):
    v, faces, cubes = (m+1)**4, 6*m*m*(m+1)**2, 4*m**3*(m+1)
    batch = min(n, 2**int(math.log2(3200000/v)))
    if batch*v*150 > .45*cp.cuda.runtime.memGetInfo()[0]:
        raise MemoryError("insufficient GPU space for this batch")
    z = np.concatenate([draw(m, min(n-i, batch), i, seed) for i in range(0, n, batch)])
    y = z/(2*math.sqrt(faces))
    rows = []
    for x in (-1, 0, 1, 2):
        w = math.exp(-x/2)/math.sqrt(faces)
        psi = faces*log_one_face(w)+4*cubes*w**6
        val = -np.expm1(np.minimum(0., w*z-psi))
        limit = math.erf(math.exp(-x/2)/math.sqrt(2))
        rows.append([x, float(val.mean()), float(val.std(ddof=1)/math.sqrt(n)), limit])
    if abs(y.mean()) > 8/math.sqrt(n) or abs(y.var()-1) > 14/math.sqrt(n):
        raise ArithmeticError("inspect the Haar moments")
    return {"m": m, "samples": n, "faces": faces, "seed": seed,
            "standardized_mean": float(y.mean()), "standardized_variance": float(y.var()),
            "standardized_fourth": float((y**4).mean()), "profile": rows}


def main():
    parser = ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    if args.check:
        err = [draw(m, 7, 2, 781001, True) for m in [1, 2, 3, 5]]
        if max(err) > 1e-11:
            raise ArithmeticError("complex matrix comparison")
        answer = {"status": "PASS", "matrix_errors": err}
    else:
        rows = [sample(m, n, 781100+m) for m, n in
                [(1, 2**19), (2, 2**19), (4, 2**18), (8, 2**17), (16, 2**16)]]
        answer = {"status": "PASS", "reference": "Haar with approximate normalization",
                  "columns": ["x", "bounded_proxy", "se", "limit"], "rows": rows}
    print(json.dumps(answer, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
