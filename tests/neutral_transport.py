"""Evaluate the local neutral observable without enumerating long paths.

Complex arrays represent spatial links in SU(N). The input has shape
(4*r,4*r,r,3,N,N) or a larger leading spatial box. Links point towards
increasing coordinates. Test configurations are deterministic numerical
fixtures, not samples from a Wilson law.
"""
from argparse import ArgumentParser
from itertools import product
import json
import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("transport consistency")


def star(a):
    return a.conjugate().swapaxes(-2,-1)


def adj(u, x):
    return (u @ x) @ star(u)


def su(x):
    y = (x-star(x))/2
    N = x.shape[-1]
    return y - (np.trace(y,axis1=-2,axis2=-1)/N)[...,None,None]*np.eye(N)


def norm2(x):
    return float(np.mean(np.sum(np.abs(x)**2,axis=(-1,-2))/x.shape[-1]))


def prefix(links, axis):
    step = np.moveaxis(links[...,axis,:,:],axis,0)
    out = np.empty_like(step)
    out[0] = np.eye(step.shape[-1])
    for i in range(1,len(out)):
        out[i] = out[i-1] @ step[i-1]
    return np.moveaxis(out,0,axis)


def data(links, r):
    require(r >= 2 and not r&(r-1))
    require(all(a>=b for a,b in zip(links.shape[:3],(4*r,4*r,r))))
    links = links[:4*r,:4*r,:r]
    home, far = slice(0,r), slice(3*r,4*r)
    x = prefix(links,0)
    y = prefix(links,1)
    a = star(x[home,home]) @ x[far,home]
    b = star(y[far,home]) @ y[far,far]
    c = star(x[far,far]) @ x[home,far]
    d = star(y[home,far]) @ y[home,home]
    loops = ((a@b)@c)@d
    lines = [x[home,home].copy(),y[home,home].copy(),prefix(links[:r,:r,:r],2)]
    return su(loops), lines


def projections(v, lines, repeats):
    r = len(v)
    sweeps = [(axis,1<<j) for j in range(1,r.bit_length()) for axis in range(3)]
    # In evaluation order: first the adjoint of the one-way transport,
    # then the transport itself, at every power of the smoothing map.
    for _ in range(repeats):
        for axis,side in sweeps+sweeps[::-1]:
            p = lines[axis]
            z = np.moveaxis(adj(p,v),axis,0)
            u = z.reshape(r//side,side,*z.shape[1:]).mean(axis=1)
            z = np.repeat(u,side,axis=0)
            v = adj(star(p),np.moveaxis(z,0,axis))
    return v


def observe(links, r, alpha):
    """For any positive alpha, evaluate the paper's f for SU(N)."""
    v, lines = data(links,r)
    y = projections(v,lines,4*(r.bit_length()-1))
    return float(np.sqrt(alpha**2+norm2(y)))


def route(links, a, b):
    x = list(a)
    u = np.eye(links.shape[-1],dtype=complex)
    for d in range(3):
        while x[d]<b[d]:
            u = u @ links[tuple(x)+(d,)]
            x[d] += 1
        while x[d]>b[d]:
            x[d] -= 1
            u = u @ star(links[tuple(x)+(d,)])
    return u


def raw_loop(links, a, r):
    x,y,z = a
    b = (x+3*r,y,z)
    c = (x+3*r,y+3*r,z)
    d = (x,y+3*r,z)
    return route(links,a,b) @ route(links,b,c) @ route(links,c,d) @ route(links,d,a)


def direct_small(links, r, v):
    """All pairs and all common midpoints at r=2, direct dyadic sums at 4."""
    sites = list(product(range(r),repeat=3))
    require(r in (2,4))
    ref = np.array([su(raw_loop(links,a,r)) for a in sites]).reshape(v.shape)
    require(np.max(np.abs(ref-v))<1e-11)
    if r==2:
        result = np.zeros_like(v)
        for a,b,z in product(sites,repeat=3):
            h = route(links,a,z) @ star(route(links,b,z))
            result[a] += adj(h,v[b])/(len(sites)**2)
        return result
    u = v
    for side,trans in [(2,True),(4,True),(4,False),(2,False)]:
        out = np.zeros_like(u)
        for a in sites:
            base = tuple(x//side*side for x in a)
            for t in product(range(side),repeat=3):
                b = tuple(i+j for i,j in zip(base,t))
                h = star(route(links,b,a)) if trans else route(links,a,b)
                out[a] += adj(h,u[b])/side**3
        u = out
    return u


def group(rng, shape, n, noise):
    a = rng.normal(size=(*shape,n,n))+1j*rng.normal(size=(*shape,n,n))
    q = np.linalg.qr(np.eye(n)+noise*a)[0]
    q *= np.where(q.diagonal(axis1=-2,axis2=-1).real<0,-1,1)[...,None,:]
    q[...,0] /= np.linalg.det(q)[...,None]
    return q


def exercise(r,n):
    rng = np.random.default_rng(981+1000*n+r)
    shape=(4*r,4*r,r)
    u=group(rng,(*shape,3),n,.075/np.sqrt(r))
    v, lines = data(u,r)
    z = projections(v,lines,1)
    out = {"side":r, "group":n}
    if r<=4:
        raw = direct_small(u,r,v)
        out["direct_error"]=float(np.max(np.abs(raw-z)))
        require(out["direct_error"]<1e-10)
    value = observe(u,r,.0002)
    require(.0002<value<=2)
    q = group(rng,shape,n,2.)
    shifted = np.empty_like(u)
    for j in range(3):
        shifted[...,j,:,:]=q @ u[...,j,:,:] @ star(np.roll(q,-1,axis=j))
    v2, lines2 = data(shifted,r)
    z2 = projections(v2,lines2,1)
    out["covariance_error"]=float(np.max(np.abs(z2-adj(q[:r,:r,:r],z))))
    out["norm_error"]=abs(value-observe(shifted,r,.0002))
    shifted[r,:,:,0,:,:] *= np.exp(2j*np.pi/n)
    out["center_error"]=abs(value-observe(shifted,r,.0002))
    out["value"]=value
    require(max(out["covariance_error"],out["norm_error"],out["center_error"])<1e-9)
    return out


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--large",action="store_true")
    sides=(2,4,8,16) if parser.parse_args().large else (2,4,8)
    print(json.dumps({"status":"PASS", "cases":[exercise(r,n)
                   for n in (2,3) for r in sides]},indent=2))
