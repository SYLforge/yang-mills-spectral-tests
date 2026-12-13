"""Pair three choices of conditional updates on the same four-dimensional chains.

The fixed schedule reuses the exterior fields and Philox streams of
sine_layer.py --scan. The other two schedules have separate random streams.
Every count below is in single-parity half sweeps.
"""
from argparse import ArgumentParser
import json
import math
from pathlib import Path
import runpy
import numpy as np
import cupy as cp

here = Path(__file__).resolve().parent
l = runpy.run_path(str(here/"sine_layer.py"))
need = l["need"]
i32 = np.int32


def schedule(R,length):
    N = 1 << ((2*(R+1)-1).bit_length())
    hb = [True]
    while len(hb)<length:
        d = 1
        while d<N:
            hb.extend([False]*(d-1))
            hb.append(True)
            d *= 2
    return N,hb[:length]


def update(g,R,seed,i,v,hb):
    count = g.n*g.M*(2*R+1)**3
    l["launch"]("replica_move",count,g.q,v,*g.dims,i32(R),g.beta,
                i32((i-1)%2),i32(not hb),np.uint64(seed),np.uint32(i))


def observe(g,R,v,F,table):
    return l["measure"](g,F,v,R,table)


def standard_error(x):
    return float(x.std(ddof=1)/math.sqrt(len(x)))


def summary(z):
    # z dimensions are samples, four observables, n chains
    m = z.mean(axis=0)
    starts = np.array_split(m,3,axis=1)
    return dict(mean=m.mean(axis=1).tolist(),
                se=[math.sqrt(sum(standard_error(y[i])**2 for y in starts))/3
                    for i in range(m.shape[0])],
                by_start=l["base"]["stats"](z))


def pair(g,R,F,key,probes,table):
    n = max(probes)
    N,hb = schedule(R,n)
    base = [g.q[3].copy(),g.q[3].copy()]
    values = {}
    # Same outer start, same fixed-schedule inner streams as sine_layer.
    v = [x.copy() for x in base]
    for j in range(1,49):
        for s in (0,1):
            l["cycle"](g,v[s],R,key+s,j,4)
        if j in (8,48):
            values["fixed_"+str(j*10)] = observe(g,R,v,F,table)
    del v
    for name,delta,steps in [("heat",20000,[True]*n),("dyadic",40000,hb)]:
        v = [x.copy() for x in base]
        for j,flag in enumerate(steps,1):
            for s in (0,1):
                update(g,R,key+delta+s,j,v[s],flag)
            if j in probes:
                values[name+"_"+str(j)] = observe(g,R,v,F,table)
        del v
    need(bool(cp.all(base[0]==g.q[3])))
    return values


def run(beta,seed,warm=1024,blocks=32,stride=12,n=36,radii=(5,10)):
    g = l["base"]["Grid"](24,8,n,beta,seed)
    rows = {r:{} for r in radii}
    table = {r:l["gpu_table"](r) for r in radii}
    for j in range(warm+blocks*stride):
        g.cycle()
        if j%32==31:
            cp.cuda.get_current_stream().synchronize()
        if j<warm or (j+1-warm)%stride:
            continue
        trial = (j-warm)//stride
        for ix,r in enumerate(radii):
            F = l["smooth"](g,l["rep"]["frames"](g,r),r)
            N,_ = schedule(r,80)
            steps = sorted(set([N,2*N-1,80]))
            values = pair(g,r,F,seed+1+trial*16+2*ix,steps,table[r])
            for k,v in values.items():
                rows[r].setdefault(k,[]).append(v)
            cp.cuda.get_current_stream().synchronize()
    data = []
    for r,values in rows.items():
        x = {k:cp.stack(q).get() for k,q in values.items()}
        for k,z in x.items():
            need(np.isfinite(z).all() and z.shape==(blocks,4,n))
        N,hb = schedule(r,80)
        ref = x["fixed_480"]
        data.append(dict(R=r,N=N,heat_indices=[i+1 for i,v in enumerate(hb) if v],
                         estimates={k:summary(q) for k,q in x.items()},
                         differences_from_480={k:summary(q-ref) for k,q in x.items()
                                               if k!="fixed_480"}))
    return dict(beta=beta,seed=seed,chains=n,warm=warm,blocks=blocks,
                stride=stride,results=data)


def main():
    p = ArgumentParser(description=__doc__)
    b = p.add_mutually_exclusive_group(required=True)
    for m in ("pilot","scan","repeat"):
        b.add_argument("--"+m,action="store_true")
    args = p.parse_args()
    if args.pilot:
        plans = [(48,1031007,8,4,4,6,(5,))]
    elif args.scan:
        plans = [(t,940050+2000*i) for i,t in enumerate((12,48,192))]
    else:
        plans = [(t,1100050+4000*i,1536,48,12,48,(5,))
                 for i,t in enumerate((48,192))]
    print(json.dumps(dict(status="PASS",columns=["first","square","second","product"],
                          rows=[run(*u) for u in plans]),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
