"""Optional variance reduction for the two-circle free energy.

The training ladders never enter the reported evaluation average. Generator
identities give the controls zero population mean under the exact Gibbs law.
No stationarity guarantee is inferred from these simulations.
"""
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
import json
import runpy
import time
import numpy as np
from scipy.special import expit
from scipy.optimize import brentq

HERE=Path(__file__).resolve().parent
dev=runpy.run_path(str(HERE/"device.py"))
run=runpy.run_path(str(HERE/"experiment.py"))
cp,need=dev["cp"],dev["check"]
i32=np.int32


@lru_cache(None)
def module():
    source="\n".join((HERE/k).read_text("utf-8") for k in ["heatbath.cu","score_control.cu"])
    return cp.RawModule(code=source,options=("--std=c++17",),backend="nvrtc")


def launch(kernel,size,args):
    kernel(((size+127)//128,),(128,),args)


def parallel(L,beta,parts,batch,key):
    # L is a pair (mode, shape) with the LONG period last.
    lat=dev["Lattice"](L[1],L[0],divide=True)
    pars=[(beta,z,z) for z in np.linspace(0.,1.,parts+1)]
    return dev["Device"](lat,pars,batch,key)


class Measure:
    def __init__(self,d,spatial=True):
        self.d=d
        t=d.lat
        need(t.divide and np.all(d.pars[:,1]==d.pars[:,2]) and
             np.ptp(d.pars[:,0])==0,"requires a diagonal path")
        a,b,c=[],[],[]
        for i,(x,mu) in enumerate(t.links):
            inc=[t.coef[abs(p)-1] for p in t.staples[i,:,3] if p]
            slopes=[s+r for _,s,r in inc]
            if mu==3 and x[3] in t.seams:
                need(all(k==-1 for k in slopes),"ordinary temporal link")
                a.append(i)
            elif mu==4:
                need(all(k==1 for k in slopes),"crossed temporal link")
                b.append(i)
            elif any(slopes):
                need(mu<3,"another temporal term")
                c.append(i)
        need(len(a)==len(b)>0 and len(c)>0,"two cut classes")
        self.count,self.scount=len(a),len(c)
        self.tags=cp.asarray(a+b,dtype=cp.int32)
        self.stags=cp.asarray(c,dtype=cp.int32)
        self.tiles=min(64,len(a))
        self.spatial=spatial
        self.blocks=cp.empty((5,2,self.tiles,d.n),cp.float64)
        self.extra=cp.empty((3,self.tiles,d.n),cp.float64)
        self.swap=cp.zeros((3,d.n),cp.float64)
        self.channel=module().get_function("seam_control")
        self.second=module().get_function("spatial_control")
        self.channels=12 if spatial else 10

    def read(self):
        d,n=self.d,self.d.n
        end=(i32(n),i32(d.batch),i32(d.lat.maxdeg),i32(self.tiles))
        launch(self.channel,2*self.tiles*n,
                      (d.q,d.st,self.tags,d.p,self.blocks,i32(self.count),*end))
        stats=self.blocks.sum(axis=2).reshape(10,n)
        self.swap[1]=stats[0]+stats[1]
        if self.spatial:
            launch(self.second,self.tiles*n,
                          (d.q,d.st,self.stags,d.co,d.p,self.extra,i32(self.scount),*end))
            extra=self.extra.sum(axis=1)
            stats=cp.concatenate((stats,extra[1:]),axis=0)
        return stats.reshape(self.channels,len(d.pars),d.batch)

    def check(self):
        d=self.d
        st=self.read()
        got=st.get()
        dt=d.scores().get()
        err=np.max(abs(got[0]+got[1]-dt[1]-dt[2]))
        if self.spatial:
            err=max(err,np.max(abs(self.extra.sum(axis=1).get()[0]-self.swap[1].get())))
        # CPU directional derivatives at three ensembles. Each affected link
        # contributes the spherical Laplacian and gradient contraction.
        for z in [0,len(d.pars)//2,len(d.pars)-1]:
            beta,path,_=d.pars[z]
            q=d.q[:,z*d.batch,:].get()
            expected=np.zeros(12)
            t=d.lat
            for l,(x,a) in enumerate(t.links):
                if a==3 and x[3] not in t.seams:
                    continue
                if not any(t.staples[l,:,3]):
                    continue
                f=t.field(q,l,1.,1.)-t.field(q,l,0.,0.)
                h=beta*t.field(q,l,path,path)
                v=f @ q[l]
                g=f @ f-v*v
                c=-3*v+f @ h-v*(q[l] @ h)
                if a<3:
                    expected[10]+=c
                    expected[11]+=g
                else:
                    j=int(a==4)
                    sign=2*j-1
                    expected[j]+=v/2
                    expected[2+j]+=c
                    expected[4+j]+=sign*(v*c+g)
                    expected[6+j]+=(f @ f)*c
                    expected[8+j]+=g
            err=max(err,np.max(abs(expected[:self.channels]-got[:,z,0])))
        need(err<2.e-8,"control arithmetic")
        return float(err)

def fit_bar(scores,scale):
    n,e,b=scores.shape
    effects=np.zeros_like(scores)
    roots=[]
    overlaps=[]
    for j in range(e-1):
        x=scale*scores[:,j,:]
        y=scale*scores[:,j+1,:]
        root=brentq(lambda a:expit(x-a).mean()-expit(a-y).mean(),
                    min(x.min(),y.min())-1,max(x.max(),y.max())+1,xtol=1e-12)
        p,q=expit(x-root),expit(root-y)
        slope=(p*(1-p)+q*(1-q)).mean()
        need(slope>1.e-6,"insufficient overlap")
        effects[:,j,:]+=p/slope
        effects[:,j+1,:]-=q/slope
        roots.append(float(root))
        overlaps.append(float(p.mean()+q.mean()))
    return sum(roots),effects,min(overlaps)


def basis(rec,mean,sd):
    z=(rec[:,0,:]+rec[:,1,:]-mean)/sd
    controls=[]
    for i in ((2,3,10) if rec.shape[1]==12 else (2,3)):
        d=rec[:,i,:]
        g=rec[:,i+6 if i<10 else 11,:]/sd
        # L F times a polynomial in the standardized score, plus the
        # derivative of the polynomial times the squared score gradient.
        controls.extend([d,z*d+g,z*(z*d+2*g),z*z*(z*d+3*g)])
    controls.extend(rec[:,i,:] for i in range(4,8))
    return np.stack(controls,axis=-1)


def estimate(data,beta):
    # data: time, component, ensemble, independent ladder
    n,_,e,b=data.shape
    need(n>=64 and n%2==0 and b>=32 and b%8==0,"training split")
    score=data[:,0]+data[:,1]
    # Both groups contain equal numbers of hot and cold starts.
    tr=np.arange(0,b,4)
    ev=np.setdiff1d(np.arange(b),tr)
    step=beta/(e-1)
    _,targets,_=fit_bar(score[:,:,tr],step)
    raw,held,overlap=fit_bar(score[:,:,ev],step)
    base=held.sum(axis=1)
    ctrl=np.zeros_like(base)
    for j in range(e):
        q=score[:,j,:][:,tr]
        m,sd=q.mean(),q.std()
        need(sd>0,"unresolved score variation")
        x=basis(data[:,:,j,:][:,:,tr],m,sd)
        cols=x.shape[-1]
        x=x.reshape(-1,cols)
        y=targets[:,j].reshape(-1)
        scale=x.std(axis=0)+1e-10
        x=(x-x.mean(axis=0))/scale
        # Ridge regression of the single-configuration influence.
        coef=np.linalg.solve((x.T @ x)/len(y)+1e-6*np.eye(cols),
                             (x.T @ (y-y.mean()))/len(y))/scale
        # At evaluation, keep the known zero population mean.
        xtest=basis(data[:,:,j,:][:,:,ev],m,sd)
        ctrl+=xtest @ coef
    a=run["contrast"](base)
    b=run["contrast"](base-ctrl)
    return dict(train=len(tr),held=len(ev),controls_per_ensemble=cols,
                raw_log=raw,raw_se=a["chain_se"],log_ratio=raw-ctrl.mean(),
                min_overlap=overlap,variance_ratio=(a["chain_se"]/b["chain_se"])**2,
                **b)


def simulate(shape,beta,parts,batch,warmup,measure,micro,seed,spatial=True,
             cpu_check=False):
    d=parallel(shape,beta,parts,batch,seed)
    met=Measure(d,spatial)
    memory=met.channels*(parts+1)*measure*batch*8
    need(memory<5*2**30,"lower sample storage")
    values=np.empty((measure,met.channels,parts+1,batch),np.float64)
    group=min(32,measure)
    tmp=cp.empty((group,met.channels,parts+1,batch),cp.float64)
    def update():
        d.sweep()
        for _ in range(micro):
            d.sweep(True)
    update()
    err=met.check() if cpu_check else None
    cp.cuda.get_current_stream().synchronize()
    tic=time.perf_counter()
    for _ in range(warmup):
        update()
        met.read()
        d.exchange(met.swap)
    for i in range(0,measure,group):
        m=min(group,measure-i)
        for j in range(m):
            update()
            tmp[j]=met.read()
            d.exchange(met.swap)
        tmp[:m].get(out=values[i:i+m])
    norm=d.diagnostic()
    need(norm<1.e-10,"normalization")
    simtime=time.perf_counter()-tic
    stats=estimate(values,beta)
    stats.update(d.swap_diagnostics())
    if shape[0]=="stack":
        nx,ny,nz,nt=shape[1]
        ratio=runpy.run_path(str(HERE/"stack_exact.py"))["stack"]((2,ny,nz,nt//2),str(beta))[0]
        stats["reference"]=-nx*float(ratio.mid())
        stats["reference_z"]=(stats["log_ratio"]-stats["reference"])/stats["chain_se"]
    return dict(mode=shape[0],dims=shape[1],beta=beta,parts=parts,chains=batch,
                warmup=warmup,measures=measure,micro=micro,seed=seed,spatial=spatial,
                first_check=err,unit=norm,simulation_seconds=round(simtime,3),
                total_seconds=round(time.perf_counter()-tic,3),
                result=stats,status="exploratory")


STACK=("stack",(3,2,2,4))
W4=("wilson",(4,4,4,4))
W6=("wilson",(6,6,6,6))
W8=("wilson",(8,8,8,8))
CASES={
    "stack_plain":(STACK,3.,20,128,512,2048,1,876401,False,True),
    "stack_full":(STACK,3.,20,128,512,2048,1,876401,True,True),
    "test_plain":(W4,1.3,20,64,256,1024,1,876402,False,True),
    "test_full":(W4,1.3,20,64,256,1024,1,876402,True,True),
    "iso4_120":(W4,1.2,20,128,640,4096,1,879311,True),
    "iso4_130a":(W4,1.3,20,128,640,6144,1,879312,True),
    "iso4_130b":(W4,1.3,32,96,768,4096,1,879313,True),
    "iso4_140":(W4,1.4,24,96,640,4096,1,879314,True),
    "iso6_160":(W6,1.6,40,64,640,4096,1,879315,True),
    "iso6_180":(W6,1.8,48,96,768,4096,1,879316,True),
    "iso6_190":(W6,1.9,48,96,768,3072,1,879317,True),
    "iso6_200":(W6,2.0,56,64,768,2048,1,879318,True),
    **{f"layer_{j}":(STACK,3.,20,64,768,1024,1,879320+j,True)
       for j in range(64)},
    **{f"repeat_{j}":(STACK,3.,20,64,768,1024,1,(j+5)*2**32+21127,True)
       for j in range(256)},
}


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("cases",nargs="+",help="run names, layer_all or repeat_all")
    p.add_argument("--out",type=Path)
    a=p.parse_args()
    if a.out:
        a.out.mkdir(parents=True,exist_ok=True)
    names=[]
    for k in a.cases:
        if k=="layer_all":
            names.extend(f"layer_{j}" for j in range(64))
        elif k=="repeat_all":
            names.extend(f"repeat_{j}" for j in range(256))
        elif k in CASES:
            names.append(k)
        else:
            p.error("unknown case "+k)
    for name in names:
        if a.out and (a.out/(name+".json")).exists():
            p.error("refusing to overwrite a previous record")
        result=simulate(*CASES[name])
        result["case"]=name
        line=json.dumps(result,sort_keys=True,allow_nan=False)
        if a.out:
            with (a.out/(name+".json")).open("x",encoding="utf-8",newline="\n") as f:
                f.write(line+"\n")
        print(line,flush=True)


if __name__=="__main__":
    main()
