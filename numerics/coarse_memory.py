"""Follow the same SU(2) chains past the short observation window.

The cooling diagnostic is computed only on copies. Clover signatures are
unrounded numbers and are not used to assign topological sectors.
"""
from argparse import ArgumentParser
from itertools import combinations,product
from pathlib import Path
import json
import runpy
import sys
import numpy as np
import cupy as cp


here=Path(__file__).resolve().parent
coarse=runpy.run_path(str(here/"coarse_faces.py"))
base=coarse["base"]
matrix=base["to_matrix"]
star=coarse["star"]
need=coarse["need"]
mod=cp.RawModule(code="\n".join((here/name).read_text("utf-8") for name in
    ["heatbath.cu","columns.cu","coarse_memory.cu"]),options=("--std=c++17",))
chill=mod.get_function("chill")
diagnostic=mod.get_function("diagnostic")
den=2*np.pi**2


def sweep(g,q):
    for m in range(4):
        for p in range(2):
            chill(((g.size//2+127)//128,), (128,),
                  (q,*g.dims,np.int32(m),np.int32(p)))


def fields(g,q):
    out=cp.empty_like(q[0])
    diagnostic(((g.size+127)//128,), (128,), (q,out,*g.dims))
    return out


def probe(g,levels=(0,12,48,192)):
    orig=g.q
    q=orig.copy()
    prev=None
    marks=[]
    for j in range(max(levels)+1):
        if j:
            sweep(g,q)
        if j not in levels:
            continue
        u=fields(g,q)
        avg=u.sum(axis=1).get()/den
        energy,clover,sign,absolute=avg.T
        need(bool(np.all(abs(sign)<=absolute+1e-8) and
                  np.all(absolute<=clover+1e-8) and
                  np.all(clover<=energy+1e-8)))
        if prev is not None:
            need(bool(np.all(energy<=prev+1e-8)))
        prev=energy.copy()
        marks.append(dict(cooling=j,chains=avg.tolist()))
    return marks


def verify():
    L=4
    g=base["Grid"](L,L,6,23,641729)
    for _ in range(2):
        g.cycle()
    a=g.q.copy()
    q=matrix(a.get()).reshape((4,g.n,L,L,L,L,2,2))
    def sh(u,k,s):
        return np.roll(u,-s,axis=4-k)
    # Compare a full deterministic sweep by staple maximization.
    parity=np.indices([L]*4).sum(axis=0)%2
    for m in range(4):
        for p in range(2):
            h=np.zeros_like(q[0])
            for b in range(4):
                if b==m:
                    continue
                h+=q[b] @ sh(q[m],b,1) @ star(sh(q[b],m,1))
                h+=sh(star(q[b]) @ q[m] @ sh(q[b],m,1),b,-1)
            v=np.sqrt((abs(h)**2).sum(axis=(-1,-2))/2)
            need(v.min()>1e-6)
            q[m]=np.where((parity==p)[None,...,None,None],
                          h/v[...,None,None],q[m])
    sweep(g,a)
    err=float(abs(q-matrix(a.get()).reshape(q.shape)).max())
    # Four cyclic leaves with the same orientation for each pair.
    def link(m,s):
        return q[m] if s==1 else star(sh(q[m],m,-1))
    def leaf(i,j,s,t):
        u,w=link(i,s),link(j,t)
        return u @ sh(w,i,s) @ star(sh(u,j,t)) @ star(w)
    energy=0.
    f=[]
    for i,j in combinations(range(4),2):
        u=leaf(i,j,1,1)
        energy+=1.-u[...,0,0].real
        b=sum(leaf(i,j,s,t) if s*t==1 else leaf(j,i,t,s)
              for s,t in product([-1,1],repeat=2))/4
        f.append((b-star(b))/2)
    def dot(i,j):
        return (star(f[i]) @ f[j])[...,0,0].real
    e2=.5*sum(dot(i,i) for i in range(6))
    pair=dot(0,5)-dot(1,4)+dot(2,3)
    ref=np.stack([energy,e2,pair,abs(pair)],axis=-1)
    err2=float(abs(ref.reshape((g.n,g.V,4))-fields(g,a).get()).max())
    need(max(err,err2)<2e-11)
    before=g.q.copy()
    probe(g,(0,1,3))
    need(bool(cp.all(g.q==before)))
    return dict(sweep_error=err,site_error=err2,sites=g.size,unchanged=True)


def follow(beta,seed,last):
    L,n,H=32,12,8
    scales=[1,2,3,4]
    g=base["Grid"](L,L,n,beta,seed)
    tab=coarse["table"](g,scales)
    blocks=[]
    # First block exactly matches the averaged frame in --repeat.
    windows=[(1856,96),(4608,96),(9216,96),(last,96)]
    stride=16
    step=0
    for start,reps in windows:
        need(start>=step)
        obs=[]
        low=1.
        while step<start+reps*stride:
            g.cycle()
            step+=1
            if step%32==0:
                cp.cuda.get_current_stream().synchronize()
            if step>start and (step-start)%stride==0:
                z,m=coarse["observe"](g,H,tab)
                need(bool(np.isfinite(z).all()))
                low=min(m,low)
                obs.append(z)
        x=np.stack(obs)
        data=[dict(t=t,**coarse["summarize"](x[:,j]))
              for j,t in enumerate(scales)]
        block=dict(start=start,finish=step,reps=reps,minimum=low,rows=data,
                   t4_chain_means=x[:,-1].mean(axis=0).tolist(),probe=probe(g))
        blocks.append(block)
        print("finished",beta,step,file=sys.stderr,flush=True)
    return dict(beta=beta,seed=seed,L=L,chains=n,H=H,stride=stride,blocks=blocks)


def main():
    p=ArgumentParser(description=__doc__)
    b=p.add_mutually_exclusive_group(required=True)
    b.add_argument("--check",action="store_true")
    b.add_argument("--long",action="store_true")
    b.add_argument("--second",action="store_true")
    a=p.parse_args()
    if a.check:
        z=verify()
    elif a.long:
        z=follow(192,4435123,18432)
    else:
        z=follow(48,4385123,18432)
    print(json.dumps(dict(status="PASS",result=z,
                 columns=["action","clover","pairing","absolute_pairing"]),
                 indent=2,allow_nan=False))


if __name__=="__main__":
    main()
