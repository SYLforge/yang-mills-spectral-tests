"""Estimate an SU(2) link modulo its center from faces on two spatial slices.

The CUDA kernel receives the spatial links only. The rotation is fitted before
looking at the axial link. Scores use the unaltered four-dimensional chain.
There is no claim of certified equilibrium or of a continuum spectral bound.
"""
from argparse import ArgumentParser
from itertools import combinations,product
from pathlib import Path
import json
import runpy
import numpy as np
import cupy as cp

here = Path(__file__).resolve().parent
grid = runpy.run_path(str(here/"columns.py"))
ops = runpy.run_path(str(here/"lattice.py"))
module = cp.RawModule(code="\n".join((here/f).read_text("utf-8") for f in
                                     ["heatbath.cu","columns.cu","align.cu"]),
                      options=("--std=c++17",))
measure = module.get_function("align_pairs")
i32 = np.int32


def need(ok):
    if not ok:
        raise ArithmeticError("spatial prediction check")


def adjoint(q):
    """Columns are images of i, j, k under quaternion conjugation."""
    mul,adj = ops["mul"],ops["adj"]
    return np.stack([mul(mul(q,u),adj(q))[...,1:] for u in np.eye(4)[1:]],axis=-1)


def observe(g,xyz,b):
    samples = xyz.shape[1]
    n = g.n*samples*b**3
    need(xyz.shape==(g.n,samples) and n*9<2**30 and b<=g.L)
    need(xyz.min()>=0 and xyz.max()<g.V)
    ids = cp.asarray(xyz,dtype=cp.int32)
    X = cp.empty((g.n,samples,b**3,3,3),cp.float64)
    measure(((n+127)//128,),(128,),(g.q[:3],ids,X,*g.dims,i32(samples),i32(b)))
    return (X.mean(axis=2)*(g.beta/3)).get()


def predict(C):
    u,s,v = np.linalg.svd(C)
    u[...,:,-1] *= np.linalg.det(u@v)[...,None]
    R = u@v
    need(np.max(abs(np.linalg.det(R)-1))<2e-11)
    return R


def scored(g,xyz,b):
    C = observe(g,xyz,b)
    R = predict(C)
    actual = adjoint(g.q[3,cp.arange(g.n)[:,None],cp.asarray(xyz)].get())
    cosine = (np.sum(R*actual,axis=(-1,-2))-1)/2
    need(np.max(abs(cosine))<1+1e-10)
    proj = np.sum(C*actual,axis=(-1,-2))/3
    sq = np.sum(C*C,axis=(-1,-2))/3
    return np.stack([proj,sq,cosine,np.arccos(np.clip(cosine,-1,1))]).mean(axis=2)


def reference(g,xyz,b):
    """Independent complex-matrix paths and signed Pauli components."""
    L,M = g.L,g.M
    q = ops["matrix"](g.q[:3].get()).reshape((3,g.n,M,L,L,L,2,2))
    gen = ops["matrix"](np.eye(4)[1:])
    def star(a):
        return a.conj().T
    def add(v,d):
        x = list(v)
        x[d] = (x[d]+1)%L
        return tuple(x)
    def vector(h):
        return np.trace(gen.conj().transpose(0,2,1)@h,axis1=1,axis2=2).real/2
    ans = np.zeros((*xyz.shape,3,3))
    for (c,s),x in np.ndenumerate(xyz):
        base = tuple(int(x)//L**j%L for j in range(3))
        t = x//L**3
        for off in product(range(b),repeat=3):
            rows = []
            for time in (t,(t+1)%M):
                def A(i,v):
                    return q[i,c,time,v[2],v[1],v[0]]
                u = np.eye(2,dtype=np.complex128)
                v = base
                for j,h in enumerate(off):
                    for _ in range(h):
                        u = u@A(j,v)
                        v = add(v,j)
                row = []
                for i,j in combinations(range(3),2):
                    f = A(i,v)@A(j,add(v,i))@star(A(i,add(v,j)))@star(A(j,v))
                    row.append(vector(u@f@star(u)))
                rows.append(np.asarray(row))
            ans[c,s] += rows[0].T@rows[1]
    return ans*(g.beta/(3*b**3))


def rotate(g,rng):
    d = (g.n,g.M,g.L,g.L,g.L,4)
    z = ops["unit"](rng.normal(size=d))
    for j in range(4):
        q = g.q[j].get().reshape(d)
        u = ops["mul"](ops["mul"](z,q),ops["adj"](np.roll(z,-1,axis=4-j)))
        g.q[j] = cp.asarray(u.reshape(g.q[j].shape))


def check():
    rng = np.random.default_rng(194118227)
    g = grid["Grid"](6,4,6,32,815107)
    for _ in range(7):
        g.cycle()
    xyz = rng.integers(g.V,size=(g.n,4),dtype=i32)
    xyz[:,0] = g.V-1
    b = 3
    original = observe(g,xyz,b)
    err = float(abs(original-reference(g,xyz,b)).max())
    old = scored(g,xyz,b)
    axial = g.q[3].copy()
    g.q[3].fill(cp.nan)
    blind = observe(g,xyz,b)
    need(np.array_equal(original,blind))
    g.q[3] = axial
    rotate(g,rng)
    gauge = float(abs(old-scored(g,xyz,b)).max())
    r = adjoint(ops["unit"](rng.normal(size=(100,4))))
    t = rng.normal(size=(100,3,3))
    pos = t @ t.transpose(0,2,1)+np.eye(3)
    polar = float(abs(r-predict(r@pos)).max())
    sign = float(abs(adjoint(axial.get())-adjoint(-axial.get())).max())
    need(max(err,gauge,polar,sign)<2e-10)
    return dict(matrix_error=err,blind=True,gauge_error=gauge,
                polar_error=polar,center_invariance=sign)


def series(L,M,n,beta,seed,warm,blocks,stride,samples,widths):
    rng = np.random.default_rng(seed+30000)
    g = grid["Grid"](L,M,n,beta,seed)
    acc = {b:[] for b in widths}
    for i in range(warm+blocks*stride):
        g.cycle()
        if i%32==31:
            cp.cuda.get_current_stream().synchronize()
        if i>=warm and (i-warm+1)%stride==0:
            xyz = rng.integers(g.V,size=(n,samples),dtype=i32)
            for b in widths:
                acc[b].append(scored(g,xyz,b))
    need(float(cp.max(abs(cp.sum(g.q*g.q,axis=-1)-1)))<1e-11)
    values = []
    for b in widths:
        data = np.array(acc[b])
        need(data.shape==(blocks,4,n) and np.isfinite(data).all())
        values.append(dict(width=b,by_start=grid["stats"](data)))
    return dict(L=L,M=M,chains=n,beta=beta,seed=seed,warm=warm,blocks=blocks,
                stride=stride,origins=samples,results=values)


def main():
    p = ArgumentParser(description=__doc__)
    b = p.add_mutually_exclusive_group(required=True)
    for s in ("check","pilot","scan","repeat","audit","large"):
        b.add_argument("--"+s,action="store_true")
    a = p.parse_args()
    if a.check:
        obj = dict(controls=check())
    else:
        if a.pilot:
            plans = [(8,4,12,48,480035,24,8,4,16,(1,2,4))]
        elif a.scan:
            plans = [(16,8,36,beta,483000+beta,768,64,8,64,(1,2,4,8))
                     for beta in (12,48,192,768)]
        elif a.repeat:
            plans = [(16,8,72,beta,580000+beta,1536,96,12,48,(1,2,4,8))
                     for beta in (48,768)]
        elif a.audit:
            plans = [(16,8,72,192,651974,1536,96,12,48,(1,2,4,8))]
        else:
            plans = [(24,16,24,beta,720193+beta,1536,64,12,24,(2,4,8,12,16))
                     for beta in (3072,49152)]
        obj = dict(columns=["projection","square","cosine","angle_radians"],
                   rows=[series(*s) for s in plans])
    print(json.dumps(dict(status="PASS",**obj),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
