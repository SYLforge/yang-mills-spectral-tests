"""Compare the periodic two-seam covariance with an analytic stack and a Wilson torus."""
from pathlib import Path
import json
import runpy
import time
import numpy as np

HERE=Path(__file__).resolve().parent
driver=runpy.run_path(str(HERE/"device.py"))
Lattice,Device,launch,cp=(driver[x] for x in ("Lattice","Device","launch","cp"))
check=driver["check"]


def collect(d,beta,nsweeps):
    # The ordinary temporal faces are in the same order on every slice.
    # The decoupled diagonal links at s=t=0 integrate to zero in each score.
    nt=d.lat.dims[3]
    by_time=[[] for _ in range(nt)]
    for r,(site,mu,nu) in zip(d.lat.faces,d.lat.labels):
        if nu==3:
            by_time[site[3]].append(r)
    faces=cp.asarray(np.asarray(by_time,dtype=np.int32))
    nf=int(faces.shape[1])
    out=cp.empty((nsweeps,nt,d.n),np.float64)
    for i in range(nsweeps):
        d.sweep()
        d.sweep(True)
        launch("layers",nt*d.n,(d.q,faces,out[i],np.int32(nf),np.int32(d.n),np.int32(nt)))
    result=out.get()
    # Independent check for the last first-chain sample using complex 2x2 matrices.
    q=d.q[:,0].get()
    cpu=driver["cpu"]
    u=cpu["matrix"](cpu["read"](q,np.asarray(by_time)))
    val=np.trace(u[:,:,0]@u[:,:,1]@u[:,:,2]@u[:,:,3],axis1=-2,axis2=-1).real.sum(axis=1)/2
    check(np.max(abs(val-result[-1,:,0]))<1.e-9,"last layer")
    return result*beta,nf


def stats(samples,beta,nf):
    # Use independent chains for the mean product in the covariance subtraction.
    n,t,b=samples.shape
    offset=samples.mean()
    z=samples-offset
    m=z.mean(axis=(0,1))
    cross=(z*np.roll(z,t//2,axis=1)).mean(axis=(0,1))
    def metric(n,a,c,d):
        return a/n-(c*c-d)/(n*(n-1))
    a,c,d=cross.sum(),m.sum(),m@m
    avg=metric(b,a,c,d)
    loo=metric(b-1,a-cross,c-m,d-m*m)
    error=np.sqrt((b-1)/b*np.sum((loo-loo.mean())**2))
    mean=offset/(beta*nf)
    se=m.std(ddof=1)/np.sqrt(b)/(beta*nf)
    return np.array([avg,error,mean,se])


def run(mode,dims,beta,batch,warm,length,seed):
    lat=Lattice(dims,mode)
    d=Device(lat,[[beta,0.,0.]],batch,seed)
    start=time.perf_counter()
    for _ in range(warm):
        d.sweep()
        d.sweep(True)
    x,nf=collect(d,beta,length)
    err=d.diagnostic()
    elapsed=time.perf_counter()-start
    check(err < 1.e-10 and np.isfinite(x).all(),"finite normalized samples")
    metric,se,mean,me=stats(x,beta,nf)
    hot=stats(x[:,:,:batch//2],beta,nf)
    cold=stats(x[:,:,batch//2:],beta,nf)
    result=dict(mode=mode,dims=dims,beta=beta,chains=batch,warmup=warm,measured=length,
                seed=seed,seconds=round(elapsed,3),metric00=metric,metric00_se=se,
                plaquette=mean,plaquette_se=me,
                hot_cold_metric_z=(hot[0]-cold[0])/np.hypot(hot[1],cold[1]))
    if mode=="stack":
        periodic=runpy.run_path(str(HERE/"stack_exact.py"))["periodic"]
        a,b=periodic(dims,str(beta))
        result.update(plaquette_z=(mean-float(a.mid()))/me,metric00_z=(metric-float(b.mid()))/se)
    return result


if __name__=="__main__":
    for args in (("stack",[3,2,2,4],6.,1024,512,4096,7550231),
                 ("wilson",[4,4,4,4],2.6,512,1536,4096,7550232)):
        print(json.dumps(run(*args),allow_nan=False),flush=True)
