"""Paired SU(2) fluctuation modes of a pinned temporal cube on a Wilson torus.

All inference and smoothing here is on copies. The unconditioned sampler
runs with the same chronological update throughout. The analytic comparison
is a large-radius weak-coupling limit. This is a finite-chain diagnostic.
"""
from argparse import ArgumentParser
import json
from pathlib import Path
import runpy
import numpy as np
import cupy as cp

here = Path(__file__).resolve().parent
rep = runpy.run_path(str(here/"tube_replica.py"))
base = rep["code"]
lib = rep["lib"]
module = cp.RawModule(code="\n".join((here/f).read_text("utf-8") for f in
                      ("heatbath.cu","columns.cu","tube_replica.cu","sine_layer.cu")),
                      options=("--std=c++17",))
i32 = np.int32
mass2 = .47893424369696343
kernels = {}


def need(ok):
    if not ok:
        raise ArithmeticError("sine layer check")


def launch(name,count,*args):
    if name not in kernels:
        kernels[name] = module.get_function(name)
    kernels[name](((count+127)//128,), (128,), args)


def cycle(g,v,R,seed,j,steps):
    n = g.n*g.M*(2*R+1)**3
    for k in range(steps+1):
        for col in range(2):
            launch("replica_move",n,g.q,v,*g.dims,i32(R),g.beta,i32(col),
                   i32(k!=0),np.uint64(seed),np.uint32(j))


def smooth(g,f,R,n=32):
    a,b = f.copy(),cp.empty_like(f)
    for _ in range(n):
        launch("smooth_frame",len(a),g.q,a,b,*g.dims,i32(R))
        a,b = b,a
    return a


def weights(R):
    s = R+1
    u = np.pi*np.arange(1,2*s)/(2*s)
    rows,eigen = [],[]
    for k in [(1,1,1),(1,1,2),(1,2,1),(2,1,1)]:
        rows.append(np.einsum("i,j,k->ijk",*(np.sin(j*u) for j in k)).ravel()/s**1.5)
        eigen.append(sum(4*np.sin(np.pi*j/(4*s))**2 for j in k))
    W = np.array(rows)
    need(abs(W @ W.T-np.eye(4)).max()<1e-12)
    return np.array(eigen), W


def measure(g,F,v,R,table):
    out = cp.empty_like(F)
    launch("relative_color",len(out),*v,F,out,*g.dims,i32(R))
    eig,weight = table
    n = (2*R+1)**3
    # Multiply four spatial modes by three imaginary components at every time.
    x = out.reshape((g.n,g.M,n,4))[:,:,:,1:]
    y = cp.stack([cp.sum(x*w[None,None,:,None],axis=2) for w in weight],axis=2)
    z = cp.sum(y*y,axis=3)*(g.beta/6)*eig
    t = z[:,:,0]
    next_modes = z[:,:,1:].mean(axis=2)
    return cp.stack([t,t*t,next_modes,t*next_modes],axis=0).mean(axis=2)


def gpu_table(R):
    return tuple(map(cp.asarray,weights(R)))


def ref(g,v,R,n):
    """Independent frame construction, smoothing and colored projections."""
    m = g.L//2
    q = lib["matrix"](g.q.get()).reshape((4,g.n,g.M,g.L,g.L,g.L,2,2))[:,0,0]
    U,V = [lib["matrix"](x.get()).reshape(g.n,g.M,g.L,g.L,g.L,2,2)[0,0] for x in v]
    def at(x):
        return tuple(t+m for t in x[::-1])
    def star(x):
        return x.conj().T
    def hop(x,d,k):
        y = list(x)
        y[d] += k
        a = q[(d,*at(x if k>0 else y))]
        return tuple(y),(a if k>0 else star(a))
    f = {}
    for a in np.ndindex((2*R+1,)*3):
        x,t = (0,0,0),np.eye(2,dtype=complex)
        for d,j in enumerate(a[::-1]):
            for _ in range(abs(j-R)):
                x,h = hop(x,d,1 if j>R else -1)
                t = t@h
        f[x] = t
    for _ in range(n):
        other = {}
        for x,t in f.items():
            y = 6*t
            for d in range(3):
                for k in [1,-1]:
                    b,a = hop(x,d,k)
                    if b in f:
                        y = y + f[b]@star(a)
            other[x] = y/np.sqrt(.5*np.trace(star(y)@y).real)
        f = other
    z = np.array([t@U[at(x)]@star(V[at(x)])@star(t) for x,t in f.items()])
    e,W = weights(R)
    bases = lib["matrix"](np.eye(4)[1:])
    components = .5*np.einsum("nab,iab->ni",z,bases.conj()).real
    modes = g.beta/6*e*np.sum((W @ components)**2,axis=1)
    return np.array(list(f.values())),modes,z


def check():
    g = base["Grid"](10,4,6,30.,419332)
    for _ in range(9):
        g.cycle()
    errors = []
    for r in (1,2,3):
        n = (2*r+1)**3
        old = g.q.copy()
        v = [g.q[3].copy() for _ in range(2)]
        for j in range(5):
            for i in range(2):
                cycle(g,v[i],r,481237+2*r+i,j,3)
        need(bool(cp.all(g.q==old)))
        ext = (np.abs(np.indices((g.L,)*3)-g.L//2).max(axis=0)>r).ravel()
        mask = cp.asarray(np.tile(ext,g.M))
        for vv in v:
            need(bool(cp.all(vv[:,mask]==g.q[3][:,mask])))
        F = smooth(g,rep["frames"](g,r),r,6)
        f,modes,y = ref(g,v,r,6)
        expected = lib["matrix"](F[:n].get())
        a = float(abs(expected-f).max())
        out = cp.empty_like(F)
        launch("relative_color",len(out),*v,F,out,*g.dims,i32(r))
        e,W = weights(r)
        u = out[:n].get()
        b = float(abs(lib["matrix"](u)-y).max())
        c = float(abs(modes-g.beta/6*e*np.sum((W @ u[:,1:])**2,axis=1)).max())
        table = gpu_table(r)
        z = measure(g,F,v,r,table)
        d = float(abs(z-measure(g,F,v[::-1],r,table)).max())
        alt = rep["rotate"](g,v,11974+r)
        G = smooth(g,rep["frames"](g,r),r,6)
        h = float(abs(z-measure(g,G,alt,r,table)).max())
        errors.append([r,a,b,c,d,h])
        need(max(a,b,c,d,h)<1e-9)
    return dict(columns=["R","smoothed_frame","relative","projection","swap","gauge"],
                errors=errors,outer_and_exterior_fixed=True)


def batch(L,M,n,beta,seed,warm,blocks,stride,radii,depths,micro):
    g = base["Grid"](L,M,n,beta,seed)
    need(max(radii)*2+2<L and blocks%2==0)
    stats = {(r,h):[] for r in radii for h in depths}
    tables = {r:gpu_table(r) for r in radii}
    for j in range(warm+blocks*stride):
        g.cycle()
        if j%32==31:
            cp.cuda.get_current_stream().synchronize()
        if j<warm or (j+1-warm)%stride:
            continue
        v_id = (j-warm)//stride
        for ix,r in enumerate(radii):
            C = rep["frames"](g,r)
            F = smooth(g,C,r)
            v = [g.q[3].copy() for _ in range(2)]
            for i in range(1,max(depths)+1):
                for p in range(2):
                    cycle(g,v[p],r,seed+1+v_id*16+2*ix+p,i,micro)
                if i in depths:
                    z = [measure(g,A,v,r,tables[r]) for A in [C,F]]
                    stats[r,i].append(cp.concatenate(z,axis=0))
            cp.cuda.get_current_stream().synchronize()
    out = []
    for (r,h),samples in stats.items():
        z = cp.stack(samples).get()
        need(np.isfinite(z).all() and z.shape==(blocks,8,n))
        e,_ = weights(r)
        target = 1/(1+mass2/(beta*e[:2]))
        out.append(dict(R=r,depth=h,reference=target.tolist(),by_start=base["stats"](z)))
    return dict(L=L,M=M,n=n,beta=beta,seed=seed,warm=warm,blocks=blocks,
                stride=stride,micro=micro,results=out)


def main():
    parser = ArgumentParser(description=__doc__)
    b = parser.add_mutually_exclusive_group(required=True)
    for s in ("check","pilot","scan","wide","repeat"):
        b.add_argument("--"+s,action="store_true")
    a = parser.parse_args()
    if a.check:
        data = check()
    else:
        if a.pilot:
            rows = [(12,8,12,24,910030,12,6,3,(2,4),(4,12),3)]
        elif a.scan:
            rows = [(24,8,36,t,940050+i*2000,1024,32,12,(5,10),(8,48),4)
                    for i,t in enumerate((12,48,192))]
        elif a.wide:
            rows = [(36,8,18,t,962330+i*2000,1536,32,16,(16,),(10,64),6)
                    for i,t in enumerate((48,192))]
        else:
            rows = [(24,8,60,t,992000+i*2000,1536,48,12,(10,),(16,96),4)
                    for i,t in enumerate((12,48))]
        names = ["first","first_square","second","product"]
        data = dict(columns=[k+"_"+v for k in ("ordered","smoothed") for v in names],
                    rows=[batch(*p) for p in rows])
    print(json.dumps(dict(status="PASS",**data),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
