"""Floating cross-check. Compare the sine inverse to the uncompressed Wick sum.

This script uses SciPy and NumPy. Its largest case needs roughly 5 GiB of RAM.
For the interval calculation use tube_trace.py and tube_trace.rs.
"""
import json
import numpy as np
from scipy.integrate import quad_vec
from scipy.special import ive


def require(ok):
    if not ok:
        raise ArithmeticError("sine comparison")


def covariance(m):
    # An auxiliary high cut and leading asymptotic tail, without interval bounds.
    def integrand(t):
        b = ive(np.arange(m),2*t)
        return 2*(b[0]+b[1])*np.einsum("i,j,k->ijk",b,b,b)
    cut = 1.e7
    vals,err = quad_vec(integrand,0.,cut,epsabs=2e-12,epsrel=2e-11)
    require(err < 1e-9)
    return vals+1/(4*np.pi**2*cut)


def inverse(m):
    # Compute the entire inverse by separable sine expansion.
    i = np.arange(1,m+1)
    S = np.sin(np.outer(i,i)*np.pi/(m+1))*np.sqrt(2/(m+1))
    H = np.einsum("ik,jk->ijk",S,S)
    w = 4*np.sin(i*np.pi/(2*m+2))**2
    lam = w[None,None,:]+w[None,:,None]+w[:,None,None]
    a = np.einsum("abc,ija->ijbc",1/lam,H,optimize=True)
    a = np.einsum("ijbc,klb->ikjlc",a,H,optimize=True)
    return np.einsum("ikjlc,mnc->ikmjln",a,H,optimize=True).reshape(m**3,m**3)


def compute(r,B):
    m = 2*r+1
    G = inverse(m)
    n = m**3
    p = G[n//2]
    h = p[n//2]
    X = np.arange(n).reshape(m,m,m)
    # A directed axis is processed once. Form B by lookup with a padded stride.
    b = np.abs(np.arange(1-m,m))
    lookup = B[np.ix_(b,b,b)].ravel()
    xyz = np.indices(X.shape).reshape(3,-1)
    address = np.array([(2*m-1)**2,2*m-1,1]) @ xyz
    trace,wedge,diag = 0.,0.,0.
    edges = []
    mass = 0.
    for i in range(3):
        a = np.moveaxis(X,i,0)
        x = a[:-1].ravel()
        y = a[1:].ravel()
        edges.append((x,y))
        green_delta = G[x,x]+G[y,y]-2*G[x,y]
        diag += np.sum(p[x]*p[y]*(.5-green_delta))
        wedge += np.sum((p[x]-p[y])**2*G[x,y])
        mass += np.sum(p[x]*p[y])
        for first in range(0,len(x),96):
            ind = slice(first,first+96)
            u,v = x[ind,None],y[ind,None]
            W = G[u,x]*p[v]*p[y]+G[v,y]*p[u]*p[x]-G[u,y]*p[v]*p[x]-G[v,x]*p[u]*p[y]
            bxy = lookup[len(lookup)//2+address[u]-address[x]]
            trace -= np.sum(W*bxy)
    require(abs(mass-(3*(p @ p)-h/2)) < 1e-11)
    trace += mass*B[0,0,0]
    if r <= 2:
        Xs = np.concatenate([x for x,y in edges])
        Ys = np.concatenate([y for x,y in edges])
        x,y = Xs[:,None],Ys[:,None]
        det = G[x,Xs]*G[y,Ys]-G[x,Ys]*G[y,Xs]
        direct = ((p[Xs]-p[Ys]) @ det) @ (p[Xs]-p[Ys])
        require(abs(direct-wedge)<1e-12)
    via_pairs = .75*h-2.5*h*h+2*(wedge+diag-trace)
    via_norm = .25*h-.5*h*h+p @ p-2*trace
    require(abs(via_pairs-via_norm)<1e-10)
    return [r,float(h),float(trace),float(via_pairs),float(via_norm)]


def main():
    B = covariance(25)
    rows = [compute(i,B) for i in range(13)]
    require(min(z[3] for z in rows[:10]) > 0 and rows[-1][3] < 0)
    z = rows[12]
    u = z[1]/4-z[1]**2/2
    require(-4.712e-6 < z[3]+u < -4.711e-6)
    print(json.dumps({"status":"PASS","scope":"numerical cross-check",
                      "columns":["R","h","trace","pairs","norm"],"rows":rows},
                     indent=2,allow_nan=False))


if __name__ == "__main__":
    main()
