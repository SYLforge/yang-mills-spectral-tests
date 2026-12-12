"""Exploratory SU(2) shifted/periodic partition ratios by independent heatbath chains.

The default small stack has an independently known character sum.
All Monte Carlo errors are diagnostics, with no theorem inferred from them.
"""
import argparse
import json
import math
from pathlib import Path
import runpy
import time
import numpy as np
from scipy.special import expit
from scipy.optimize import brentq

HERE=Path(__file__).resolve().parent


def need(ok,what):
    if not ok:
        raise RuntimeError(what)


def path(beta,parts,route):
    z=np.linspace(0.,1.,parts+1)
    if route=="seam":
        return np.array([(beta,s,0.) for s in z])
    if route=="null":
        return np.array([(beta,s,.5) for s in z])
    if route=="thermal":
        return np.array([(beta*(1-s),0.,0.) for s in z]+[(beta*s,1.,0.) for s in z[1:]])
    if route=="two":
        return np.array([(beta,.5*s,.5*s) for s in z]+[(beta,.5+.5*s,.5-.5*s) for s in z[1:]])
    raise ValueError("path")


def contrast(values):
    """Independent columns are complete runs, each containing the time history."""
    n,b=values.shape
    need(b%2==0 and b>=8 and n%2==0 and n>=8,"blocks")
    chain=values.mean(axis=0)
    def se(x):
        return float(x.std(ddof=1)/np.sqrt(len(x)))
    error=se(chain)
    hot,cold=chain[:b//2],chain[b//2:]
    diff=values[:n//2].mean(axis=0)-values[n//2:].mean(axis=0)
    return dict(chain_se=error,naive_se=float(values.std(ddof=1)/np.sqrt(n*b)),
                hot_minus_cold=float(hot.mean()-cold.mean()),
                hot_cold_se=math.hypot(se(hot),se(cold)),
                early_minus_late=float(diff.mean()),early_late_se=se(diff))


def estimate(pars,scores,details=False):
    # scores has axes [sweep, base/left/right, ensemble, chain].
    v=np.asarray(pars).copy()
    v[:,1:]*=v[:,:1]
    delta=np.diff(v,axis=0)
    n,three,g,b=scores.shape
    need(three==3 and g==len(v) and np.isfinite(scores).all(),"scores")
    fluctuations=np.zeros((n,b))
    roots=[]
    overlaps=[]
    # Bennett equation. At the population solution E0 sigmoid(delta-c)
    # equals E1 sigmoid(c-delta), with c=log(Z1/Z0).
    for i,w in enumerate(delta):
        x=np.einsum("j,ijb->ib",w,scores[:,:,i,:])
        y=np.einsum("j,ijb->ib",w,scores[:,:,i+1,:])
        def fun(c):
            return expit(x-c).mean()-expit(c-y).mean()
        lo,hi=min(x.min(),y.min())-1.,max(x.max(),y.max())+1.
        root=brentq(fun,lo,hi,xtol=1.e-12)
        f0=expit(x-root)
        f1=expit(root-y)
        slope=(f0*(1-f0)+f1*(1-f1)).mean()
        need(slope>1.e-6,"poor overlap, subdivide the path")
        fluctuations+=(f0-f1)/slope
        roots.append(float(root))
        overlaps.append(float(f0.mean()+f1.mean()))
    ratio=math.fsum(roots)
    diagnostics=contrast(fluctuations)
    result=dict(log_ratio=ratio,deficit=-.5*math.expm1(ratio),
                deficit_se=.5*math.exp(ratio)*diagnostics["chain_se"],
                min_overlap=min(overlaps),**diagnostics)
    if details:
        result["increments"]=roots
        result["overlaps"]=overlaps
    return result


def run(mode,dims,beta,route,parts,batch,warm,measure,micro,seed,exchange=False,
        details=False,archive=None,divide=False):
    device=runpy.run_path(str(HERE/"device.py"))
    cp=device["cp"]
    lat=device["Lattice"](dims,mode,divide=divide)
    if divide:
        new_path=runpy.run_path(str(HERE/"doubling_geometry.py"))["cut_path"]
        pars=new_path(beta,parts,route)
    else:
        pars=path(beta,parts,route)
    d=device["Device"](lat,pars,batch,seed)
    need(warm>0 and measure>=8 and measure%2==0 and batch>=8 and micro>=0,"settings")
    need(measure*d.n*24<2**31,"reduce scores array")
    samples=np.empty((measure,3,len(pars),batch),dtype=np.float64)
    group=min(64,measure)
    scratch=cp.empty((group,3,len(pars),batch),dtype=cp.float64)
    def step():
        d.sweep()
        for _ in range(micro):
            d.sweep(True)
    cp.cuda.get_current_stream().synchronize()
    start=time.perf_counter()
    for _ in range(warm):
        step()
        if exchange:
            d.exchange(d.scores())
    for start_i in range(0,measure,group):
        count=min(group,measure-start_i)
        for j in range(count):
            step()
            scratch[j]=d.scores()
            if exchange:
                d.exchange(scratch[j])
        scratch[:count].get(out=samples[start_i:start_i+count])
    norm=d.diagnostic()
    elapsed=time.perf_counter()-start
    need(norm<1.e-10,"normalization")
    if archive:
        with Path(archive).open("xb") as f:
            np.savez(f,pars=pars,scores=samples)
    result=estimate(pars,samples,details)
    if divide:
        # The positive orientation is 2 log Z(L) - log Z(2L).
        result.pop("deficit")
        result.pop("deficit_se")
        result["one_minus_ratio"]=-math.expm1(-result["log_ratio"])
        result["one_minus_ratio_se"]=math.exp(-result["log_ratio"])*result["chain_se"]
    if exchange:
        result.update(d.swap_diagnostics())
    # The first endpoint is the ordinary periodic model except on the null route.
    if route!="null":
        w=samples[:,0,0,:]/lat.nbase
        result.update(plaquette=float(w.mean()),plaquette_se=contrast(w)["chain_se"])
    if route=="null":
        result["reference"]=0.
    elif divide and mode=="stack":
        nx,ny,nz,nt=dims
        true=runpy.run_path(str(HERE/"stack_exact.py"))["stack"]((2,ny,nz,nt//2),str(beta))[0]
        result["reference"]=-nx*float(true.mid())
    elif mode=="stack":
        true=runpy.run_path(str(HERE/"stack_exact.py"))["stack"](dims,str(beta))[0]
        result["reference"]=float(true.mid())
    if "reference" in result and result["chain_se"]>0:
        result["reference_z"]=(result["log_ratio"]-result["reference"])/result["chain_se"]
    return dict(method="Bennett ratios with independent heatbath chains",
                status="exploratory",mode=mode,dims=list(dims),beta=beta,route=route,
                intervals_per_leg=parts,ensembles=len(pars),chains_per_ensemble=batch,
                warmup=warm,measurements=measure,overrelaxation=micro,seed=seed,exchange=exchange,
                max_unit_error=norm,simulation_seconds=round(elapsed,3),
                links_per_sweep=d.n*sum(map(len,lat.colors)),result=result)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode",choices=("stack","wilson"),default="stack")
    parser.add_argument("--dims",nargs=4,type=int,default=[3,2,2,4])
    parser.add_argument("--beta",type=float,default=6.)
    parser.add_argument("--route",choices=("seam","null","thermal","two"),default="seam")
    parser.add_argument("--parts",type=int,default=16)
    parser.add_argument("--batch",type=int,default=64)
    parser.add_argument("--warm",type=int,default=128)
    parser.add_argument("--measure",type=int,default=512)
    parser.add_argument("--micro",type=int,default=1)
    parser.add_argument("--seed",type=int,default=468798001)
    parser.add_argument("--exchange",action="store_true",help="exchange neighboring ensembles after each sweep")
    parser.add_argument("--details",action="store_true")
    parser.add_argument("--archive",help="optional path for a new local NPZ diagnostic archive")
    return run(**vars(parser.parse_args()))


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
