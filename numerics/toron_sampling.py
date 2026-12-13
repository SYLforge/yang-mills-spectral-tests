"""Full-period SU(2) commutator in a four-dimensional box.

The grouped output keeps every initialization separate. The asymptotic
mean is 1/2, but the logarithmic correction is sizeable on these boxes.
Requires the CUDA environment for plane_move.py. Use --quick for a smoke test.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import math
import runpy
import sys
import numpy as np
import cupy as cp

HERE = Path(__file__).resolve().parent
lib = runpy.run_path(str(HERE/"plane_move.py"))
Collective, require = lib["Collective"], lib["require"]
raw = lib["base"]
cu = cp.RawModule(code=raw["code"]+r"""
extern "C" __global__ void winding_pairs(const Q *q,Real *out,int L,int nc,Real beta) {
    int id=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*L;
    if(id>=nc*V) return;
    int x=id%V,c=id/V;
    Q h[4];
    for(int m=0;m<4;m++) h[m]=straight_at(q+(m*nc+c)*V,x,m,L,L);
    Real a=0.,b=0.,p=0.,u=0.,v=0.,z=0.;
    for(int m=0;m<4;m++) {
        p+=1.-fabs(h[m].x);
        for(int n=m+1;n<4;n++) {
            Q diff=madd(prod(h[n],h[m]),-1.,prod(h[m],h[n]));
            Real y=.5*beta*dot(diff,diff);
            a+=y;
            b+=y*y;
            u+=exp(-y);
            v+=exp(-4.*y);
            z+=exp(-.25*y);
        }
    }
    int stride=V*nc;
    out[id]=p/4.;
    out[id+stride]=a/6.;
    out[id+2*stride]=b/6.;
    out[id+3*stride]=u/6.;
    out[id+4*stride]=v/6.;
    out[id+5*stride]=z/6.;
}
""", options=("--std=c++17",))
measure = cu.get_function("winding_pairs")


def full(d, store):
    measure(((d.size+127)//128,), (128,), (d.q, store, *d.dims, d.beta))
    return store.mean(axis=-1)


def validate():
    d = Collective(4, 12, 71., 1246812)
    store = cp.empty((6, d.n, d.V), cp.float64)
    for j in range(8):
        d.sweep()
        d.move(j, steps=4)
    samples = full(d, store).get()
    # The alternate kernel explicitly walks all four sides of the loop.
    shapes = d.shape_data.copy()
    shapes[-1] = d.L
    d.shape_data = shapes
    scan = d.read()[:, -1].get()
    approx = np.vstack([d.line_loss().get(), d.beta*scan[0], d.beta**2*scan[1]])
    err = np.max(abs(samples[:3]-approx))
    require(err < 1.e-10 and np.all((samples[3:] > 0) & (samples[3:] <= 1)))
    return float(err)


def trial(L, n, beta, seed, warm, blocks, stride, steps):
    d = Collective(L, n, beta, seed)
    store = cp.empty((6, d.n, d.V), cp.float64)
    values = cp.empty((blocks, 8, n), dtype=cp.float64)
    for j in range(warm+blocks*stride):
        d.sweep()
        d.sweep(True)
        d.sweep(True)
        d.move(j, steps=steps)
        if j >= warm and (j-warm+1) % stride == 0:
            i = (j-warm)//stride
            values[i, :6] = full(d, store)
            values[i, 6:] = d.read()[0, [0, -1]]*beta
        if j % 64 == 63:
            cp.cuda.get_current_stream().synchronize()
    v = values.get()
    acc = float(d.count.mean().get())/d.number
    require(np.isfinite(v).all() and d.norm_error() < 1.e-11 and .1 < acc < .95)
    answer = {}
    for name, group in zip(["identity", "flat", "haar"], np.split(v, 3, axis=2)):
        means = group.mean(axis=0)
        m = group.shape[0]//2
        change = group[m:].mean(axis=0)-group[:m].mean(axis=0)
        answer[name] = {"mean": means.mean(axis=1).tolist(),
                        "se": (means.std(axis=1, ddof=1)/math.sqrt(n//3)).tolist(),
                        "late_minus_early_z": (math.sqrt(n//3)*change.mean(axis=1)
                                               /change.std(axis=1, ddof=1)).tolist()}
    return dict(L=L, n=n, beta=beta, seed=seed, warm=warm, blocks=blocks, stride=stride,
                smooth=steps, acceptance=acc, by_start=answer)


def main():
    p = ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group(required=True)
    for mode in ["check", "quick", "series", "fresh"]:
        g.add_argument("--"+mode, action="store_true")
    args = p.parse_args()
    if args.check:
        print(json.dumps({"status": "PASS", "two_kernel_error": validate()}, indent=2))
        return
    if args.quick:
        schedule = [(4, 24, 1024, 57980048, 80, 32, 3, 4)]
    elif args.series:
        schedule = [(4, 144, 2**e, 94302800+e, 1536, 512, 4, 5) for e in [8, 12, 16, 20, 24]]
    else:
        schedule = [(4, 288, 2**e, 90274100+e, 4096, 1024, 4, 6) for e in [16, 24]]
    rows = []
    for params in schedule:
        rows.append(trial(*params))
        print("finished", params, file=sys.stderr, flush=True)
    fields = ["one_minus_abs_polyakov", "Y", "Y_squared", "exp_minus_Y",
              "exp_minus_4Y", "exp_minus_Y_over_4", "plaquette_loss", "half_loop_loss"]
    print(json.dumps({"status": "PASS", "fields": fields, "rows": rows}, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
