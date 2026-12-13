"""Interval check of the sign of the first conditional-variance coefficient.

Rust sums signed products of integers. A Fourier approximation only proposes
a symmetric integer table. Its residual and the roundoff allowance for the
contracted table are checked separately. No CUDA installation is needed.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
import os
import json
import runpy
import subprocess

from flint import arb,ctx
import numpy as np

here = Path(__file__).resolve().parent
green = runpy.run_path(str(here/"wilson_green.py"))["green"]
g3 = runpy.run_path(str(here/"tube_green.py"))["green"]


def require(ok):
    if not ok:
        raise ArithmeticError("trace certificate")


@lru_cache(maxsize=None)
def recur(x):
    if x[3] <= 1:
        return green(x,512,160)
    y = [*x]
    y[-1] -= 1
    back = []
    for i in range(4):
        z = y.copy()
        z[i] = abs(z[i]-1)
        back.append(recur(tuple(sorted(z))))
    a = recur(tuple(sorted(y)))
    return back[3]+2*y[3]*(4*a-sum(back))/sum(y)


@lru_cache(maxsize=None)
def cov(i,j,k):
    # Translation-invariant covariance of a spatial link plus its next copy.
    v = 2*(recur((0,i,j,k))+recur(tuple(sorted((1,i,j,k)))))
    require(v>0 and v.rad()<arb("1e-120"))
    return v


def tabulate(r):
    l = 2*r+2
    n = 2*l
    x = np.arange(n)
    p = 4*np.sin(np.pi*x/n)**2
    f = p[:,None,None]+p[None,:,None]+p[None,None,:]
    f[0,0,0] = np.inf
    g = np.fft.ifftn(1/f).real
    nz = tuple(np.sort(np.indices((l+1,)*3),axis=0))
    raw = np.rint(g[nz]*(2**52))
    require(np.max(abs(raw)) < 2**51)
    cert = raw.astype(np.int64)
    ids = np.minimum(x,n-x)

    def residual(a,d):
        tab = a[np.ix_(ids,ids,ids)]
        diff = 6*tab-sum(np.roll(tab,i,k) for i in [1,-1] for k in range(3))
        diff[0,0,0] -= 2**d
        return diff

    # Correct the low bits with a second Poisson solve. The residual test
    # below only uses the final integer table.
    diff = residual(cert,52)
    dev = diff-diff[0,0,0]
    step = np.rint(256*np.fft.ifftn(np.fft.fftn(dev)/f).real[nz])
    require(np.max(abs(step)) < 2**40)
    cert = 256*cert-step.astype(np.int64)
    require(np.max(abs(cert)) < 2**59)
    diff = residual(cert,60)
    span = int(diff.max())-int(diff.min())
    require(span <= 64)
    # The eight signed images of the center column. Symmetry is exact.
    xx = np.arange(1,l)
    ix = np.abs(xx-l//2)
    jx = np.minimum(xx+l//2,2*l-xx-l//2)
    pp = 0
    for i in range(8):
        pp += (-1)**i.bit_count()*cert[np.ix_(*(ix if not i&(1<<j) else jx
                                                for j in range(3)))]
    pp = (pp+(1<<18))>>19
    require(pp.min() >= 0)
    # Eight residuals, half with each sign. The row sum of the positive
    # inverse is at most (r+1)^2/2. Final rounding costs at most 2^(-42).
    err = arb(2*span*(r+1)**2)/2**60+arb(1)/2**42
    return cert,err,pp


def weight_total(r):
    # The sum of b over the whole difference cube, including all signs.
    mass = arb(0)
    for i in range(2*r+1):
        for j in range(i,2*r+1):
            for k in range(j,2*r+1):
                copies = [0,1,3,6][len({i,j,k})]
                copies *= 2**sum(t>0 for t in (i,j,k))
                mass += copies*cov(i,j,k)
    return mass


def value(r,exe):
    cert,err,pp = tabulate(r)
    raw = str(r)+" "+" ".join(map(str,cert.ravel()))
    data = subprocess.check_output([str(exe)],input=raw,text=True)
    # Weights for one direction, grouped by unsigned offsets up to permutation.
    tr = arb(0)
    used = set()
    for row in data.splitlines():
        i,j,k,w = map(int,row.split())
        require(0 <= i <= j <= k <= 2*r and (i,j,k) not in used)
        used.add((i,j,k))
        tr += 3*cov(i,j,k)*w/2**123
    require(bool(used) or r == 0)
    # Entrywise error in a column and in its contraction with B. For each
    # of the four terms either factor p runs over a subset of the cube.
    h = arb(int(pp[r,r,r]))/2**41+arb(0,err.upper())
    d0 = arb(sum(int(x)**2 for x in pp.ravel()))/2**82
    mass = arb(sum(int(x) for x in pp.ravel()))/2**41
    size = pp.size
    total = mass+size*err
    d = d0+arb(0,(2*total*err).upper())
    # For each of four terms bound the p-pair error by twice its mass
    # times the entry error, and the G error by Cauchy on shifted p columns.
    # The largest Dirichlet entry is at most the infinite diagonal (< 0.26).
    trunc = 12*weight_total(r)*err*(d0+2*total*err+2*arb(".26")*total)
    tr += arb(0,trunc.upper())
    v = cov(0,0,0)*(3*d-h/2)-tr
    out = h/4-h*h/2+d-2*v
    require(out.rad() < arb("0.0001"))
    if r == 0:
        require(out.contains(arb(1)/18))
    if r <= 6:
        exact = g3(r)
        origin = exact[0,0,0]
        require(h.contains(arb(origin.numerator)/origin.denominator))
        ds = sum(w*w for w in exact.values())
        require(d.contains(arb(ds.numerator)/ds.denominator))
    u = h/4-h*h/2
    f = out+u
    require(u > 0)
    def su(n):
        return n*n*f/4-u
    def unitary(n):
        return (n*n-1)*f/4+u
    if r <= 9:
        require(f > 0 and su(2) > 0)
    if r == 10:
        require(f > 0 and su(2) < 0 and su(3) > 0)
    if r == 11:
        require(f > 0 and su(3) < 0 and su(4) > 0)
    if r >= 12:
        threshold = [163,4,3,3,2,2][r-12]
        require(f < 0 and unitary(threshold) < 0 and unitary(threshold-1) > 0)
    attenuation = out+3*h*h/2
    require(attenuation > 0 if r <= 16 else attenuation < 0)
    return [r,h.str(14),d.str(14),v.str(14),out.str(14),f.str(15),
            su(3).str(11),unitary(2).str(11),attenuation.str(11),len(used)]


def main():
    ctx.prec = 2200
    b = cov(0,0,0)
    require(arb("0.36") < b < arb("0.38"))
    require(green((0,0,0)) < arb("0.259"))
    require((2-16*green((0,0,0,0))-(1-4*b)).contains(0))
    for x in [(0,1,2,3),(1,3,7,16),(1,9,12,14)]:
        require(recur(x).overlaps(green(x)))
    with TemporaryDirectory() as d:
        exe = Path(d)/("contract.exe" if os.name == "nt" else "contract")
        subprocess.run(["rustc","--edition=2021","-C","overflow-checks=yes","-O",
                        str(here/"tube_trace.rs"),"-o",str(exe)],check=True)
        rows = [value(r,exe) for r in range(18)]
    print(json.dumps({"status":"PASS","B0":b.str(28),"slope":(1-4*b).str(28),
                      "columns":["R","G","squared_norm","trace","SU2","F","SU3",
                                 "U2","SU2_product","offsets"],"rows":rows},indent=2))


if __name__ == "__main__":
    main()
