"""Four-dimensional SU(2) measurements of smoothly averaged plaquettes.

Use exact averaging over the negative jumps by reverse dynamic programming.
All sampling comparisons are at finite volume. An ordered anchor return and
the unscaled linear curl are controls. Use --check for a matrix reference.
"""
from argparse import ArgumentParser
from itertools import combinations
import json
import runpy
from pathlib import Path
from math import sqrt
import numpy as np
import cupy as cp

here=Path(__file__).resolve().parent
base=runpy.run_path(str(here/"columns.py"))
matrix=base["to_matrix"]
mod=cp.RawModule(code="\n".join((here/f).read_text("utf-8") for f in
                    ["heatbath.cu","columns.cu","coarse_faces.cu"]),
                 options=("--std=c++17",))
functions={}
i32=np.int32


def need(x):
    if not x:
        raise ArithmeticError("four-dimensional frame or moment test")


def launch(name,n,*args):
    if name not in functions:
        functions[name]=mod.get_function("coarse_"+name)
    functions[name](((n+127)//128,), (128,), args)


def table(g,scales):
    k=max(scales)-1
    coords=np.indices([2*k+1]*4).reshape((4,-1))-k
    sites=(coords+g.L//2).T @ (g.L**np.arange(4))
    need(g.L==g.M and sites.min()>=0 and sites.max()<g.V)
    weights=[]
    for t in scales:
        b=np.maximum(t*t-coords*coords,1.)
        a=np.prod(np.exp(-coords*coords/b)*(abs(coords)<t),axis=0)
        weights.append(a/np.linalg.norm(a))
    return cp.asarray(sites,dtype=i32),cp.asarray(weights)


def frames(g,H):
    # First use a fixed return down the fourth coordinate then toward
    # the spatial center in coordinate order on the zero slice.
    a,b=g.ab
    launch("return",g.size,g.q,a,*g.dims)
    if not H:
        return a,1.
    h=H
    while h>1:
        for i in (3,2,1,0):
            launch("axis",g.size,g.q,a,b,*g.dims,i32(i),i32(h))
            a,b=b,a
        h//=2
    m=float(cp.min(cp.sum(a*a,axis=-1)))
    need(m>1e-24)
    launch("project",g.size,a,i32(g.size))
    return a,sqrt(m)


def curls(g,D,sites,x,y):
    k=len(sites)
    F=cp.empty((g.n,k,4),dtype=cp.float64)
    C=cp.empty_like(F)
    launch("faces",k*g.n,g.q,D,sites,F,C,*g.dims,i32(k),i32(x),i32(y))
    return F,C


def observe(g,H,tab):
    sites,w=tab
    outputs=[]
    D,minimum=frames(g,H)
    for a,b in combinations(range(4),2):
        F,C=curls(g,D,sites,a,b)
        # No summation over chains, planes or Lie coordinates at this step.
        v=cp.stack((F[:,:,1:],C[:,:,1:]),axis=0)
        vec=cp.stack([cp.sum(v*q[None,None,:,None],axis=2) for q in w],axis=0)
        y,z=vec[:,0],vec[:,1]
        first=cp.sum(y*y,axis=-1)*(g.beta/3)
        second=cp.sum(z*z,axis=-1)*(g.beta/3)
        error=cp.sum((y-z)**2,axis=-1)*(g.beta/3)
        outputs.append(cp.stack([first,first*first,second,error],axis=-1))
        del F,C
    # Return one list per scale, per chain, with all six planes averaged.
    return cp.stack(outputs,axis=0).mean(axis=0).get(),minimum


def star(x):
    return np.swapaxes(x.conj(),-1,-2)


def asq(x):
    return np.stack([x[...,0,0].real,x[...,0,0].imag,
                     x[...,0,1].real,x[...,0,1].imag],axis=-1)


def verify():
    # Small torus. Compare the CUDA calculation with complex matrices
    # and an independent expansion of the recursion on a single chain.
    L=8
    g=base["Grid"](L,L,6,64,1713611)
    for _ in range(6):
        g.cycle()
    q=matrix(g.q[:,0].get()).reshape((4,L,L,L,L,2,2))
    I=np.eye(2,dtype=np.complex128)
    def hop(x,a,d):
        y=list(x)
        y[3-a]=(y[3-a]+d)%L
        y=tuple(y)
        return y,(q[(a,)+x] if d>0 else star(q[(a,)+y]))
    def ret(x):
        z=I
        for a in (3,0,1,2):
            k=(0 if a==3 else L//2)-x[3-a]
            for _ in range(abs(k)):
                x,u=hop(x,a,1 if k>0 else -1)
                z=z @ u
        return z
    D=frames(g,0)[0]
    d=np.array([ret(x) for x in np.ndindex((L,)*4)]).reshape((L,L,L,L,2,2))
    errs=[float(abs(asq(d).reshape((-1,4))-D[0].get()).max())]
    for h in [4,2]:
        for a in (3,2,1,0):
            axis=3-a
            # Horner expansion of the axis sum.
            y=d.copy()
            prev=star(np.roll(q[a],1,axis=axis))
            for j in range(1,h):
                y=d+prev @ np.roll(y,1,axis=axis)
            d=y/h
    d=d/np.sqrt(np.sum(abs(d)**2,axis=(-2,-1),keepdims=True)/2)
    D0=frames(g,4)[0]
    errs.append(float(abs(asq(d).reshape((-1,4))-D0[0].get()).max()))
    tab=table(g,[1,2,3])
    ids=tab[0].get()
    def link(a):
        return star(d) @ q[a] @ np.roll(d,-1,axis=3-a)
    fe=ce=0.
    for a,b in combinations(range(4),2):
        F,C=curls(g,D0,tab[0],a,b)
        y,z=link(a),link(b)
        u,v=np.roll(z,-1,axis=3-a),np.roll(y,-1,axis=3-b)
        f=asq(y @ u @ star(v) @ star(z)).reshape((-1,4))[ids]
        c=asq(y+u-v-z).reshape((-1,4))[ids]
        fe=max(fe,float(abs(F[0].get()-f).max()))
        ce=max(ce,float(abs(C[0].get()-c).max()))
    errs.extend([fe,ce])
    old,_=observe(g,4,tab)
    rng=np.random.default_rng(147831)
    w=rng.normal(size=(L,L,L,L,4))
    G=matrix(w/np.linalg.norm(w,axis=-1,keepdims=True))
    for a in range(4):
        p=G @ q[a] @ star(np.roll(G,-1,axis=3-a))
        g.q[a,0]=cp.asarray(asq(p).reshape((-1,4)))
    new,_=observe(g,4,tab)
    errs.append(float(abs(new-old).max()))
    if max(errs)>=2e-11:
        raise ArithmeticError(("frame components",errs))
    return dict(names=["ordered","averaged","faces","linear_curl","gauge"],
                sites=len(ids),errors=errs)


def summarize(data):
    # data[sample,chain,entry]. The last entry is a mean square, not an RMS.
    def stat(m):
        return np.array([m[0],.6*m[1]/m[0]**2,m[2],m[3]])
    def stats(y):
        m=y.mean(axis=0)
        z=stat(m)
        J=np.eye(4)
        J[1,0]=-2*z[1]/m[0]
        J[1,1]=.6/m[0]**2
        return z,(y-m) @ J.T
    def se(y):
        return np.sqrt(sum(q.var(axis=0,ddof=1)/len(q) for q in
                           np.array_split(y,3,axis=0)))/3
    x=data.mean(axis=0)
    y,v=stats(x)
    starts={}
    for s,z in zip(["identity","commuting","haar"],np.array_split(x,3)):
        a,b=stats(z)
        starts[s]=[a.tolist(),(b.std(axis=0,ddof=1)/sqrt(len(z))).tolist()]
    t,r=np.array_split(data,2)
    f,u=stats(t.mean(axis=0))
    h,w=stats(r.mean(axis=0))
    return dict(values=y.tolist(),se=se(v).tolist(),
                by_start=starts,window_z=((h-f)/se(w-u)).tolist())


def run(L,n,beta,seed,H=4,scales=(1,2,3,4),warm=1536,reps=80,stride=16):
    g=base["Grid"](L,L,n,beta,seed)
    need(L//2-max(scales)+1>=sum(2**j-1 for j in range(1,H.bit_length())))
    tab=table(g,scales)
    out={h:[] for h in [0,H]}
    low=1.
    for i in range(warm+reps*stride):
        g.cycle()
        if i%32==31:
            cp.cuda.get_current_stream().synchronize()
        if i<warm or (i+1-warm)%stride:
            continue
        for h in out:
            z,m=observe(g,h,tab)
            low=min(m,low)
            need(bool(np.isfinite(z).all()))
            out[h].append(z)
    vals=[]
    for h,q in out.items():
        a=np.stack(q)
        for i,t in enumerate(scales):
            v=tab[1][i]
            z0=float(v.sum()**2/g.V)
            vals.append(dict(steps=h,t=t,periodic_free=.5*(1-z0),
                             **summarize(a[:,i])))
    return dict(L=L,chains=n,beta=beta,seed=seed,H=H,warm=warm,reps=reps,
                stride=stride,raw_frame_minimum=low,rows=vals)


def main():
    p=ArgumentParser(description=__doc__)
    b=p.add_mutually_exclusive_group(required=True)
    for x in ("check","pilot","scan","repeat"):
        b.add_argument("--"+x,action="store_true")
    a=p.parse_args()
    if a.check:
        rows=[verify()]
    elif a.pilot:
        rows=[run(16,6,48,2763021,warm=16,reps=6,stride=4)]
    elif a.scan:
        rows=[run(16,48,k,3216369+i*70000) for i,k in enumerate([12,48,192,768])]
    else:
        rows=[run(32,12,k,4385123+i*50000,H=8,warm=1856,reps=96,stride=16)
              for i,k in enumerate([48,192])]
    print(json.dumps(dict(status="PASS",columns=
        ["variance","fourth_ratio","curl_variance","mean_square_difference"],rows=rows),
        indent=2,allow_nan=False))


if __name__=="__main__":
    main()
