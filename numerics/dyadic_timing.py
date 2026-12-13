"""Wall times on the local CUDA system for inner moves only.

After kernel warmup, time one descendant over all temporal layers.
Outer sweeps, initializing copies and observing the pair are excluded.
The arithmetic is the same as in dyadic_layer.py. Times are not a
reproducibility condition.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import runpy
import time
import numpy as np
import cupy as cp

d = runpy.run_path(str(Path(__file__).with_name("dyadic_layer.py")))
l = d["l"]


def timing(g,R,reps):
    N,hb = d["schedule"](R,80)
    results = {}
    count = 0
    streams = cp.cuda.get_current_stream()
    for t in range(reps+2):
        seq = ["fixed_80","fixed_480","heat_80","dyadic_80","dyadic_twice"]
        # Cycle through positions to reduce thermal/order dependence.
        k = t%len(seq)
        for name in seq[k:]+seq[:k]:
            seed = 334001+count
            count += 1
            v = g.q[3].copy()
            streams.synchronize()
            start = time.perf_counter_ns()
            if name.startswith("fixed"):
                for j in range(1,int(name.split("_")[1])//10+1):
                    l["cycle"](g,v,R,seed,j,4)
            else:
                steps = 2*N-1 if name=="dyadic_twice" else 80
                for j in range(1,steps+1):
                    d["update"](g,R,seed,j,v,hb[j-1] or name=="heat_80")
            streams.synchronize()
            ms = (time.perf_counter_ns()-start)*1e-6
            if t>=2:
                results.setdefault(name,[]).append(ms)
            l["need"](bool(cp.all(cp.isfinite(v))))
            del v
    return dict(R=R,N=N,half_sweeps_twice=2*N-1,
                milliseconds={key:np.quantile(z,[.25,.5,.75]).tolist()
                              for key,z in results.items()})


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--bench", action="store_true",required=True)
    ap.add_argument("--reps", type=int,default=25)
    args = ap.parse_args()
    if args.reps<1:
        raise ValueError("positive repetitions required")
    g = l["base"]["Grid"](24,8,36,192,332789)
    for _ in range(48):
        g.cycle()
    props=cp.cuda.runtime.getDeviceProperties(0)
    model=props["name"]
    if isinstance(model,bytes):
        model=model.decode("ascii")
    print(json.dumps(dict(status="PASS",model=model,reps=args.reps,
           columns=["quartile1","median","quartile3"],units="milliseconds",
           rows=[timing(g,r,args.reps) for r in [5,10]]),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
