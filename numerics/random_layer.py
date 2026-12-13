"""Paired SU(2) experiment with random reflection counts.

The variable-length kernels use one word per chain and temporal layer.
A schedule can be shared across the pair as a negative control. A shared
schedule always uses separate heatbath noise. The Wilson experiment is
finite, and its Gaussian predictions are comparisons only.
"""
from argparse import ArgumentParser
from pathlib import Path
from random import Random
from math import pi,cos,sin
import runpy
import json
import numpy as np
import cupy as cp

here=Path(__file__).resolve().parent
dy=runpy.run_path(str(here/"dyadic_layer.py"))
draw=runpy.run_path(str(here/"random_gap.py"))["zero"]
layer=dy["l"]
need=layer["need"]
i32=np.int32
mod=cp.RawModule(code="\n".join((here/f).read_text("utf-8") for f in
                 ("heatbath.cu","columns.cu","tube_replica.cu","random_gap.cu")),
                 options=("--std=c++17",))
move=mod.get_function("gap_move")


def transition(g,v,R,seed,words,endpoints):
    s=(2*R+1)**3
    ids=np.argsort(-words[:,0],kind="stable")
    rows=np.stack((ids,words[ids,0]+int(endpoints),words[ids,1]),axis=1)
    q=cp.asarray(rows,dtype=i32)
    active=len(ids)
    for t in range(1,int(rows[0,1])+1):
        while rows[active-1,1]<t:
            active-=1
        move(((s*active+127)//128,), (128,),
             (g.q,v,*g.dims,i32(R),g.beta,q,i32(active),i32(endpoints),
              np.uint64(seed),np.uint32(t)))


def verify():
    g=layer["base"]["Grid"](10,4,6,48,3019127)
    for _ in range(4):
        g.cycle()
    R=3
    wid=g.n*g.M
    counts=np.arange(wid,dtype=i32)%7
    first=(np.arange(wid,dtype=i32)//5)%2
    words=np.stack((counts,first),axis=1)
    largest=0.
    for mode in (False,True):
        v=g.q[3].copy()
        transition(g,v,R,3274715,words,mode)
        chk=cp.empty_like(v).reshape((wid,-1,4))
        for d,f in sorted(set(map(tuple,words))):
            alt=g.q[3].copy()
            for i in range(1,d+int(mode)+1):
                micro=not (mode and i in (1,d+1))
                layer["launch"]("replica_move",wid*(2*R+1)**3,g.q,alt,*g.dims,
                                i32(R),g.beta,i32((f+i-1)%2),i32(micro),
                                np.uint64(3274715),np.uint32(i))
            hit=cp.asarray(np.flatnonzero((counts==d)&(first==f)))
            chk[hit]=alt.reshape((wid,-1,4))[hit]
        largest=max(largest,float(cp.max(abs(chk.reshape(v.shape)-v))))
    need(largest<1e-12)
    return dict(layers=wid,modes=2,maximum=largest)


def words(rng,m,n):
    w=[(draw(rng,m),rng.randrange(2)) for _ in range(n)]
    return np.array(w,dtype=i32)


def gaussian(R):
    m=2*(R+1)
    need(m>=6)
    a=pi/m
    b=cos(a/2)**2
    N=1<<(m-1).bit_length()
    y=sin(N*a)/(N*sin(a))
    return dict(mirror=[1.,1.5],endpoints=[1.,1.+b*b*(1+cos(a)**2)/8],
                shared=[1.-b/2,1.+b*b/(8*(1-b/2)**2)],
                twice=[1.-b*y**4,1.],longer=[1.-b*y**12,1.])


def sample(g,R,labels,seed,table):
    F=layer["smooth"](g,layer["rep"]["frames"](g,R),R)
    output={}
    for j,(what,refresh) in enumerate([("mirror",False),("endpoints",True),
                                       ("shared",True)]):
        v=[g.q[3].copy(),g.q[3].copy()]
        for s in (0,1):
            transition(g,v[s],R,seed+2*j+s,labels[0 if what=="shared" else s],refresh)
        output[what]=layer["measure"](g,F,v,R,table)[:2]
        del v
    v=[g.q[3].copy(),g.q[3].copy()]
    N,flags=dy["schedule"](R,6*(1<<(2*R+1).bit_length())-5)
    for t,h in enumerate(flags,1):
        for s in (0,1):
            dy["update"](g,R,seed+6+s,t,v[s],h)
        if t in (2*N-1,6*N-5):
            output["twice" if t==2*N-1 else "longer"]=layer["measure"](g,F,v,R,table)[:2]
    return output


def report(z):
    # Samples x chains x two powers of squared length. Keep chain means.
    y=z.mean(axis=0)
    def stat(m):
        return np.array([m[0],.6*m[1]/m[0]**2])
    def summarize(y):
        v=y.mean(axis=0)
        f=stat(v)
        g=np.array([[1.,0.],[-2*f[1]/v[0],.6/v[0]**2]])
        return f,(y-v) @ g.T
    def errors(t):
        return np.sqrt(sum(q.var(axis=0,ddof=1)/len(q) for q in
                           np.array_split(t,3,axis=0)))/3
    m,w=summarize(y)
    groups={}
    for s,q in zip(["identity","commuting","haar"],np.array_split(y,3,axis=0)):
        a,b=summarize(q)
        groups[s]=[a.tolist(),(b.std(axis=0,ddof=1)/np.sqrt(len(q))).tolist()]
    x0,x1=np.array_split(z,2,axis=0)
    f0,t0=summarize(x0.mean(axis=0))
    f1,t1=summarize(x1.mean(axis=0))
    return dict(mean=m.tolist(),se=errors(w).tolist(),by_start=groups,
                window_z=((f1-f0)/errors(t1-t0)).tolist()),w


def main_run(beta,seed,L=16,n=72,warm=1536,reps=64,stride=12,R=5):
    g=layer["base"]["Grid"](L,8,n,beta,seed)
    T=layer["gpu_table"](R)
    rng=Random(seed+1000000)
    totals=[]
    data={}
    for i in range(warm+reps*stride):
        g.cycle()
        if i%32==31:
            cp.cuda.get_current_stream().synchronize()
        if i<warm or (i+1-warm)%stride:
            continue
        trial=(i-warm)//stride
        pairs=[words(rng,2*(R+1),n*g.M) for _ in range(2)]
        totals.extend(p[:,0] for p in pairs)
        vals=sample(g,R,pairs,seed+1+16*trial,T)
        for k,z in vals.items():
            data.setdefault(k,[]).append(z.T.get())
    series={k:np.stack(x) for k,x in data.items()}
    out={}
    gradients={}
    for k,x in series.items():
        need(np.isfinite(x).all() and x.shape==(reps,n,2))
        out[k],gradients[k]=report(x)
    for k in out:
        if k=="longer":
            continue
        diff=gradients[k]-gradients["longer"]
        a=np.array(out[k]["mean"])-out["longer"]["mean"]
        w=np.sqrt(sum(q.var(axis=0,ddof=1)/len(q) for q in np.array_split(diff,3)))/3
        out[k]["paired_difference"]=a.tolist()
        out[k]["paired_se"]=w.tolist()
    c=np.concatenate(totals).astype(np.float64)
    return dict(beta=beta,seed=seed,L=L,R=R,chains=n,warm=warm,reps=reps,stride=stride,
             counts=[len(c),float(c.mean()),float((c*c).mean()),float(c.max())],
             massless=gaussian(R),estimates=out)


def main():
    p=ArgumentParser(description=__doc__)
    b=p.add_mutually_exclusive_group(required=True)
    for name in ("check","pilot","scan","repeat"):
        b.add_argument("--"+name,action="store_true")
    a=p.parse_args()
    if a.check:
        result=dict(check=verify())
    elif a.pilot:
        result=dict(rows=[main_run(192,3910560,n=12,warm=32,reps=8,stride=6)])
    elif a.scan:
        result=dict(rows=[main_run(beta,3310580+j*8000) for j,beta in enumerate([48,192])])
    else:
        result=dict(rows=[main_run(192,3610316,L=24,n=54,warm=1792,reps=64,stride=16)])
    print(json.dumps(dict(status="PASS",columns=["first","fourth_ratio"],**result),
                     indent=2,allow_nan=False))


if __name__=="__main__":
    main()
