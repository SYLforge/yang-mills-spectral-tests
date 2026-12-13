"""Two temporal replicas of one SU(2) cube inside a four-dimensional Wilson field.

The two copies use independent random streams after the split. Short and long
conditional runs are compared. Finite transition counts do not guarantee mixing.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import math
import runpy
import numpy as np
import cupy as cp

here = Path(__file__).resolve().parent
code = runpy.run_path(str(here/"columns.py"))
lib = runpy.run_path(str(here/"lattice.py"))
green = runpy.run_path(str(here.parent/"tests/tube_green.py"))["green"]
module = cp.RawModule(code="\n".join((here/f).read_text("utf-8") for f in
                                    ["heatbath.cu","columns.cu","tube_replica.cu"]),
                      options=("--std=c++17",))
i32 = np.int32
kernels = {}


def run(name, n, *args):
    if name not in kernels:
        kernels[name] = module.get_function("replica_"+name)
    kernels[name](((n+127)//128,), (128,), args)


def require(ok):
    if not ok:
        raise ArithmeticError("conditional cube check")


def put(g, r):
    require(2*r+2 < g.L)
    tab = green(r)
    # Axis order is immaterial here because the source has full cubic symmetry.
    return cp.asarray(np.array([float(v) for v in tab.values()], np.float64))


def frames(g, r):
    count = g.n*g.M*(2*r+1)**3
    u = cp.empty((count, 4), cp.float64)
    run("frame", count, g.q, u, *g.dims, i32(r))
    return u


def score(g, r, p, u, v):
    out = cp.empty_like(u)
    run("score", len(out), g.q, v, u, p, out, *g.dims, i32(r))
    angles = out.reshape(g.n,g.M,-1,4).sum(axis=2)
    L = g.L
    z = v[:,L//2*(1+L+L*L)::L**3]
    s = angles.copy()
    s[:,:,0] = 0.
    a,b,c,d = cp.moveaxis(s,-1,0)
    e,f,h,j = cp.moveaxis(z,-1,0)
    w = cp.stack((-b*f-c*h-d*j,b*e+c*j-d*h,c*e+d*f-b*j,d*e+b*h-c*f),axis=-1)
    return z.copy(),w,angles[:,:,0]


def step(g, r, v, seed, j):
    count = g.n*g.M*(2*r+1)**3
    for micro in [0,1,1]:
        for parity in range(2):
            run("move", count, g.q, v, *g.dims, i32(r), g.beta, i32(parity),
                i32(micro), np.uint64(seed), np.uint32(j))


def fields(g, r, p, u, v, h):
    (z,w,k),(zz,ww,kk) = [score(g,r,p,u,vv) for vv in v]
    a = z-zz
    b = a-(w-ww)
    beta = g.beta
    raw = beta/6*cp.sum(a*a,axis=2)
    mse = beta/6*cp.sum(b*b,axis=2)
    cross = beta/6*cp.sum(a*b,axis=2)
    dh = .5*(k+kk)
    j = 1+3*h/beta
    first = (h+cross)/j
    second = (mse+h+3*h*h/beta-dh)/(j*j)
    return cp.stack([raw,first,second,beta*(second-h),beta*mse,
                     beta*dh,raw-second,first-second],axis=0).mean(axis=2)


def cpu(g, r, v):
    """Sum first and second derivatives directly using complex matrices."""
    q = lib["matrix"](g.q.get()).reshape((4,g.n,g.M,g.L,g.L,g.L,2,2))
    k = lib["matrix"](v.get()).reshape((g.n,g.M,g.L,g.L,g.L,2,2))
    T = lib["matrix"](np.eye(4)[1:])
    p = green(r)
    a = g.L//2
    C = {}
    def mat(x):
        return (0,0,a+x[2],a+x[1],a+x[0])
    def star(w):
        return w.conj().T
    def dot(z,w):
        return (star(z) @ w).trace().real*.5
    for x in p:
        y = [0,0,0]
        m = np.eye(2,dtype=complex)
        for j in range(3):
            for _ in range(abs(x[j])):
                if x[j] > 0:
                    m = m @ q[j][mat(y)]
                    y[j] += 1
                else:
                    y[j] -= 1
                    m = m @ star(q[j][mat(y)])
        C[x] = m
    center = k[mat((0,0,0))]
    force = np.zeros((2,2),complex)
    curvature = 0.
    for x,f in C.items():
        z = k[mat(x)]
        for j in range(3):
            for sign in [-1,1]:
                y = list(x)
                y[j] += sign
                y = tuple(y)
                bottom = mat(x if sign > 0 else y)
                top = (0,1,*bottom[2:])
                A,B = q[j][bottom],q[j][top]
                if sign < 0:
                    A,B = star(A),star(B)
                yz = k[mat(y)]
                w = A @ yz @ star(B)
                for axis in T:
                    dx = float(p[x])*(star(f) @ axis @ f @ z)
                    force -= dot(dx,w)*(axis @ center)
                    curvature += float(p[x])**2*dot(z,w)/3
                    if y in p:
                        dy = float(p[y])*(star(C[y]) @ axis @ C[y] @ yz)
                        curvature -= dot(dx,A @ dy @ star(B))/3
    return force,curvature-float(p[(0,0,0)])


def rotate(g,v,seed):
    rand = np.random.default_rng(seed)
    O = lib["unit"](rand.standard_normal((g.n,g.M,g.L,g.L,g.L,4)))
    mul,adj = lib["mul"],lib["adj"]
    def link(row,axis):
        h = np.roll(O,-1,axis=4-axis)
        return cp.asarray(mul(mul(O,row.get().reshape(O.shape)),adj(h)).reshape(row.shape))
    for j in range(4):
        g.q[j] = link(g.q[j], j)
    return [link(y,3) for y in v]


def check():
    errors = []
    for r in [0,1,2,3]:
        g = code["Grid"](10,4,6,18.,844500+r)
        for _ in range(4):
            g.cycle()
        p = put(g,r)
        h = float(p[p.size//2])
        u = frames(g,r)
        v = [g.q[3].copy() for _ in range(2)]
        old = g.q.copy()
        for i in range(6):
            for j in range(2):
                step(g,r,v[j],844750+2*r+j,i)
        require(bool(cp.all(old == g.q)))
        f = np.max(abs(np.indices((g.L,)*3)-g.L//2),axis=0).ravel() > r
        mask = cp.asarray(np.tile(f,g.M))
        for vv in v:
            require(bool(cp.all(vv[:,mask] == g.q[3][:,mask])))
            require(float(abs(cp.sum(vv*vv,axis=-1)-1).max()) < 5e-13)
        z,w,k = score(g,r,p,u,v[0])
        a,b = cpu(g,r,v[0])
        e = float(np.max(abs(a-lib["matrix"](w[0,0].get()))))
        l = float(abs(b-k[0,0]))
        raw = fields(g,r,p,u,v,h)
        v = rotate(g,v,862300+r)
        new = fields(g,r,p,frames(g,r),v,h)
        err = float(abs(new-raw).max())
        require(max(e,l,err) < 1e-10)
        errors.append([r,e,l,err])
    return {"status":"PASS","columns":["R","score","Hessian","gauge"],
            "errors":errors,"original_and_boundary_preserved":True}


def trial(beta,n,seed,warm,blocks,stride,steps,rr=(0,1,2,3)):
    g = code["Grid"](10,8,n,beta,seed)
    weights = {r:put(g,r) for r in rr}
    h = {r:float(p[p.size//2]) for r,p in weights.items()}
    rows = {r:{s:[] for s in steps} for r in rr}
    for cycle in range(warm+blocks*stride):
        g.cycle()
        if cycle < warm or (cycle-warm+1) % stride:
            if cycle % 32 == 31:
                cp.cuda.get_current_stream().synchronize()
            continue
        trial_id = (cycle-warm)//stride
        for r in rr:
            u = frames(g,r)
            v = [g.q[3].copy() for _ in range(2)]
            for i in range(1,max(steps)+1):
                for j in range(2):
                    step(g,r,v[j],seed+1+trial_id*16+2*r+j,i)
                if i in steps:
                    rows[r][i].append(fields(g,r,weights[r],u,v,h[r]))
        cp.cuda.get_current_stream().synchronize()
    result = []
    for r in rr:
        for i in steps:
            x = cp.stack(rows[r][i]).get()
            require(np.isfinite(x).all())
            result.append({"radius":r,"cycles":i,"G":h[r],"estimate":code["stats"](x)})
    return {"L":g.L,"M":g.M,"beta":beta,"n":n,"seed":seed,"warm":warm,
            "blocks":blocks,"stride":stride,"probes":result}


def main():
    p = ArgumentParser(description=__doc__)
    b = p.add_mutually_exclusive_group(required=True)
    for name in ["check","pilot","series","long","repeat"]:
        b.add_argument("--"+name,action="store_true")
    args = p.parse_args()
    if args.check:
        print(json.dumps(check(),indent=2))
        return
    if args.pilot:
        schedule = [(24,24,834110,24,8,4,[2,8])]
    elif args.series:
        schedule = [(beta,96,840000+i*2000,768,48,8,[6,32])
                    for i,beta in enumerate([12,48,192,768])]
    elif args.repeat:
        # Fresh seeds for the five series cells with |late-minus-early| > 2.5.
        schedule = [(beta,192,880000+i*4000,1536,96,12,[6,32],radii)
                    for i,(beta,radii) in enumerate([(12,(1,)),(48,(1,)),
                                                      (192,(3,)),(768,(2,3))])]
    else:
        schedule = [(beta,96,860000+i*2000,1536,64,12,[8,64],(2,3))
                    for i,beta in enumerate([12,192])]
    labels = ["raw","cross","Hessian","beta_times_Hessian_minus_G",
              "beta_times_residual","beta_times_curvature_shift",
              "raw_minus_Hessian","cross_minus_Hessian"]
    result = {"status":"PASS","columns":labels,"exteriors":"finite Wilson chains",
              "rows":[trial(*row) for row in schedule]}
    print(json.dumps(result,indent=2,allow_nan=False))


if __name__ == "__main__":
    main()
