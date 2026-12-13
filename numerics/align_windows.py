"""Continue the large-width starts with fixed streams and inspect cooled copies.

The production state is not cooled. The first window is a replay of width 16
from align.py --large, including each choice of measurement origins.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import runpy
import numpy as np
import cupy as cp


here = Path(__file__).resolve().parent
a = runpy.run_path(str(here/"align.py"))
copies = runpy.run_path(str(here/"column_cooling.py"))


def run(beta,ends):
    L,M,n,b,seed = 24,16,24,16,720193+beta
    g = a["grid"]["Grid"](L,M,n,beta,seed)
    rng = np.random.default_rng(seed+30000)
    windows = []
    obs = []
    index = 0
    for k in range(1,ends[-1]+1):
        g.cycle()
        if k%64==0:
            cp.cuda.get_current_stream().synchronize()
        if ends[index]-k<768 and (ends[index]-k)%12==0:
            ids = rng.integers(g.V,size=(n,24),dtype=np.int32)
            obs.append(a["scored"](g,ids,b))
        if k==ends[index]:
            snap = copies["inspect"](g,[0,16,80])
            z = np.asarray(obs)
            a["need"](np.isfinite(snap).all() and z.shape==(64,4,n))
            chain = z.mean(axis=0)
            metrics = np.vstack([chain[[0,3]],snap[0,0]*beta/(6*g.V),
                                 snap[1,0],snap[2,0],snap[2,1]])
            windows.append(dict(end=k,by_start=a["grid"]["stats"](z),
                                per_chain=metrics.T.tolist()))
            index += 1
            obs.clear()
    return dict(L=L,M=M,beta=beta,chains=n,seed=seed,width=b,
                samples=24,stride=12,blocks=64,windows=windows)


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--check",action="store_true")
    g.add_argument("--track",action="store_true")
    args = p.parse_args()
    if args.check:
        out = copies["check"]()
    else:
        out = dict(status="PASS",
                   columns=["projection","angle","raw_scaled_face_loss",
                            "action_16","action_80","clover_80"],
                   start_order=["identity","commuting","haar"],
                   rows=[run(t,[2304,4608,9216]) for t in (3072,49152)])
    print(json.dumps(out,indent=2,allow_nan=False))
