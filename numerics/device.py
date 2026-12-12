"""CuPy driver, explicit independent-chain layout and sampler controls."""
from functools import lru_cache
import json
from pathlib import Path
import runpy
import numpy as np
import cupy as cp

HERE=Path(__file__).resolve().parent
cpu=runpy.run_path(str(HERE/"lattice.py"))
Lattice,check=cpu["Lattice"],cpu["check"]
i32=np.int32
u32=np.uint32
u64=np.uint64


@lru_cache(None)
def kernel(name):
    return module().get_function(name)


@lru_cache(None)
def module():
    return cp.RawModule(code=(HERE/"heatbath.cu").read_text("utf-8"),
                        options=("--std=c++17",),backend="nvrtc")


def launch(name,size,args):
    block=128
    kernel(name)(((size+block-1)//block,),(block,),args)


class Device:
    def __init__(self,lat,pars,batch,seed):
        self.lat=lat
        self.pars=np.asarray(pars,np.float64)
        check(self.pars.ndim==2 and self.pars.shape[1]==3 and len(self.pars)>0,"ensemble parameters")
        check(np.isfinite(self.pars).all() and np.all(self.pars[:,0]>=0),"beta")
        check(np.all((self.pars[:,1:]>=0)&(self.pars[:,1:]<=1)),"seam couplings")
        check(0<=seed<2**64 and batch>0 and batch%2==0,"seed or batch")
        self.batch=batch
        self.seed=seed
        self.n=n=batch*len(pars)
        check(n*max(lat.size,len(lat.faces))<2**30,"32-bit index limit")
        self.tiles=min(128,(len(lat.faces)+15)//16)
        total_bytes=n*(lat.size*32+self.tiles*24)
        check(total_bytes<0.65*cp.cuda.runtime.memGetInfo()[0],"reduce number of simultaneous chains")
        self.q=cp.empty((lat.size,n,4),dtype=np.float64)
        self.partial=cp.empty((3,self.tiles,n),dtype=np.float64)
        self.st=cp.asarray(lat.staples)
        self.faces=cp.asarray(lat.faces)
        self.co=cp.asarray(lat.coef)
        self.p=cp.asarray(self.pars)
        self.colors=[cp.asarray(v) for v in lat.colors]
        self.step=0
        self.swap_round=0
        self.swap_totals=cp.zeros(n,dtype=cp.int32)
        self.swap_mask=cp.empty(n,dtype=cp.int32)
        self.swap_labels=cp.arange(n,dtype=cp.int32)
        launch("start",lat.size*n,(self.q,i32(lat.size),i32(n),i32(batch),u64(seed)))

    def sweep(self,micro=False):
        self.step+=1
        check(self.step<2**32,"counter range")
        for tags in self.colors:
            launch("update",len(tags)*self.n,
                   (self.q,self.st,tags,self.co,self.p,i32(len(tags)),i32(self.n),i32(self.batch),
                    i32(self.lat.maxdeg),u64(self.seed),u32(self.step),i32(micro)))

    def scores(self):
        launch("measure",self.tiles*self.n,
               (self.q,self.faces,self.co,self.partial,i32(len(self.lat.faces)),
                i32(self.n),i32(self.tiles)))
        return self.partial.sum(axis=1).reshape((3,len(self.pars),self.batch))

    def diagnostic(self):
        return float(cp.max(abs(cp.sum(self.q**2,axis=-1)-1.)).get())

    def exchange(self,scores):
        check(self.swap_round<2**31-1,"exchange counter")
        parity=self.swap_round%2
        self.swap_round+=1
        pairs=(len(self.pars)-parity)//2
        if pairs==0:
            return
        span=pairs*self.batch
        args=i32(self.n),i32(self.batch),i32(parity),i32(pairs)
        launch("swap_test",span,(scores,self.p,self.swap_mask,self.swap_totals,self.swap_labels,
                                 *args,u64(self.seed),u32(self.swap_round)))
        launch("swap_states",span*self.lat.size,(self.q,self.swap_mask,*args,i32(self.lat.size)))

    def swap_diagnostics(self):
        labels=self.swap_labels.get()
        check(np.array_equal(np.sort(labels),np.arange(self.n)) and
              np.all(labels%self.batch==np.arange(self.n)%self.batch),"exchange permutations")
        trials=np.asarray([(self.swap_round+1-j%2)//2 for j in range(len(self.pars)-1)])
        rates=self.swap_totals.get().reshape(-1,self.batch)[:-1].mean(axis=1)/trials
        check(np.all((rates>=0)&(rates<=1)),"swap rate")
        return dict(exchange_min=float(rates.min()),exchange_mean=float(rates.mean()))


def local_tests():
    from scipy.special import ive
    answers=cp.empty(4,dtype=cp.uint32)
    launch("random_reference",1,(answers,))
    check(answers.get().tolist()==[0x6627E8D5,0xE169C58D,0xBC57AC4C,0x9B00DBD8],"Philox reference")
    ks=np.array([0.,.1,.8,.999,1.,1.2,2.,4.,8.,16.,48.],np.float64)
    n=262144
    out=cp.empty((len(ks),n,4),np.float64)
    kval=cp.asarray(ks)
    launch("density_samples",len(ks)*n,(kval,out,i32(len(ks)),i32(n),u64(7418857433)))
    mean=out.mean(axis=1).get()
    se=(out.std(axis=1)/np.sqrt(n)).get()
    ex=np.zeros_like(mean)
    ex[1:,0]=ive(2,ks[1:])/ive(1,ks[1:])
    second=np.zeros_like(mean)
    second[0]=.25
    second[1:,1:]=(ex[1:,0]/ks[1:])[:,None]
    second[1:,0]=1-3*second[1:,1]
    e2=(out**2).mean(axis=1).get()
    s2=((out**2).std(axis=1)/np.sqrt(n)).get()
    z1=float(np.max(abs(mean-ex)/se))
    z2=float(np.max(abs(e2-second)/s2))
    err=float(cp.max(abs(cp.sum(out**2,axis=2)-1)).get())
    check(z1<6 and z2<6 and err<1e-12,"conditional moment test")
    return dict(draws=len(ks)*n,largest_mean_z=z1,largest_second_z=z2,max_norm_error=err)


def lattice_tests():
    results=[]
    for mode,dims in (("stack",(3,2,2,4)),("wilson",(3,3,3,4)),("wilson",(4,4,4,4))):
        lat=Lattice(dims,mode)
        d=Device(lat,[[2.3,.24,.51],[0.,1.,1.],[5.,0.,1.]],32,9128345)
        q=d.q[:,0,:].get()
        fields=cp.empty((lat.size,4),dtype=np.float64)
        launch("probes",lat.size,(d.q,d.st,d.co,fields,i32(d.n),i32(lat.size),i32(lat.maxdeg)))
        ref=np.stack([lat.field(q,i,.24,.51)*2.3 for i in range(lat.size)])
        diff=float(np.max(abs(ref-fields.get())))
        vals=d.scores().get()
        err=0.
        for j in (0,16,32,64,95):
            v=lat.scores(d.q[:,j,:].get(),matrices=True)
            err=max(err,float(np.max(abs(v-vals.reshape(3,-1)[:,j]))))
        for _ in range(20):
            d.sweep()
        before=d.scores().get()
        d.sweep(True)
        after=d.scores().get()
        delta=after-before
        micro=float(abs(delta[0]+d.pars[:,1,None]*delta[1]+d.pars[:,2,None]*delta[2])[[0,2]].max())
        norm=d.diagnostic()
        check(err<1e-10 and diff<1e-10 and norm<1e-12 and micro<1e-9,"GPU consistency")
        q=d.q[:,0,:].get()
        d2=Device(lat,d.pars,32,9128345)
        for _ in range(20):
            d2.sweep()
        d2.sweep(True)
        repeat=float(cp.max(abs(d.q-d2.q)).get())
        check(repeat==0.,"device repeatability")
        results.append(dict(mode=mode,dims=dims,staple_error=diff,measurement_error=err,
                            unit_error=norm,micro_error=micro,replication_error=repeat))
    return results


def main():
    reference=local_tests()
    lattice=lattice_tests()
    lat=Lattice((2,2,2,4),"wilson")
    d=Device(lat,[[2.3,.1,.1]]*7,32,441122)
    start=d.q.get()
    perm=np.arange(d.n).reshape(7,32)
    for k in range(9):
        d.exchange(d.scores())
        for j in range(k%2,6,2):
            perm[[j,j+1]]=perm[[j+1,j]]
    check(np.array_equal(d.q.get(),start[:,perm.ravel()]) and
          np.array_equal(d.swap_labels.get(),perm.ravel()),"equal-coupling exchange")
    swaps=d.swap_diagnostics()
    check(swaps["exchange_min"]==1.,"equal-coupling swap rate")
    return dict(status="PASS",conditional=reference,geometry=lattice,swaps=swaps)


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
