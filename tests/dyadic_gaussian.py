"""Exact dyadic polynomial identities and finite Gaussian transition tests."""
from itertools import product
from math import pi,sin,cos
import json
import numpy as np


def need(ok):
    if not ok:
        raise ArithmeticError("reflection schedule")


def reflected(t,n,kind):
    # Coordinates are columns in the whitened norm. First parity projects to e1.
    s,c = np.sin(t),np.cos(t)
    R = np.array([[c,-s],[s,c]])
    L = np.diag([1.,0.])
    B = R @ L @ R.T
    x = L
    for j in range(1,n+1):
        p = B if j%2 else L
        if j==n:
            x = p @ x
        else:
            x = (2*p-np.eye(2)) @ x
    return x[kind]


def exact(max_n):
    # T_0=1, T_1=x and T_n=2xT_{n-1}-T_{n-2}.
    x = np.array([0,1],dtype=object)
    one = np.array([1],dtype=object)
    T = [one,x]
    U = [one,2*x]
    for n in range(2,max_n):
        for a in [T,U]:
            y = np.convolve(2*x,a[-1])
            y[:n-1] -= a[-2]
            a.append(y)
    bits = 0
    N = 2
    acc = one
    while N<=max_n:
        acc = np.convolve(acc,T[N//2])
        need(np.array_equal(N*acc,U[N-1]))
        need(sum(acc)==1)
        bits = max(bits,max(abs(k).bit_length() for k in acc))
        N *= 2
    return bits


def gaps(n,p):
    return [1<<k for k in range(n.bit_length()-1)]*p


def energy_op(B,g):
    # Independent route via the two Gaussian coordinate updates.
    r = B.shape[0]
    q = np.block([[np.eye(r),-B],[-B.T,np.eye(r)]])
    lam,V = np.linalg.eigh(q)
    need(lam.min()>0)
    root = (V*np.sqrt(lam)) @ V.T
    inv = (V/np.sqrt(lam)) @ V.T
    I = np.eye(2*r)
    seq = [True]
    for j in g:
        seq += [False]*(j-1)+[True]
    X = I
    for i,refresh in enumerate(seq):
        mask = np.arange(2*r)//r==i%2
        X = (I-(1 if refresh else 2)*mask[:,None]*q) @ X
    Z = root @ X @ inv
    return np.linalg.svd(Z,compute_uv=False)


def gaussian():
    rng = np.random.default_rng(940735)
    largest = 0.
    n = 0
    for size in (2,5,10,17):
        a,b = [np.linalg.qr(rng.normal(size=(size,size)))[0] for _ in range(2)]
        x = np.linspace(0,1.55,size)
        x[0] = .012
        B = (a*np.cos(x)) @ b.T
        for seq in [[2],[1,2,4,8],[3,4,2],[5,1,7,3,6],gaps(32,3)]:
            th = np.sort(abs(np.prod(np.cos(np.outer(x,seq)),axis=1)))[::-1]
            r = energy_op(B,seq)
            largest = max(largest,float(abs(r[:size]-th).max()),float(r[size:].max()))
            n += 1
    need(largest<2e-10)
    return n,largest


def laplace(R):
    s = R+1
    N = 1 << (2*s-1).bit_length()
    t = np.cos(np.arange(1,2*s)*np.pi/(2*s))
    K = np.abs((t[:,None,None]+t[None,:,None]+t[None,None,:])/3)
    theta = np.arccos(K)
    prop = np.ones_like(theta)
    for d in gaps(N,1):
        prop *= np.cos(d*theta)
    err = float(abs(prop-np.sin(N*theta)/(N*np.sin(theta))).max())
    need(err<1e-11)
    bound = 1/(N*sin(pi/(2*s)))
    need(float(abs(prop).max()) <= bound+1e-12 and bound<=.5)
    return [R,len(t)**3,N,1+2*(N-1),float(abs(prop).max()**2),
            float(np.max(K)**(2*N-2)),bound**2,err]


def main():
    n,d = gaussian()
    err = 0.
    for t,k in product((.01,.1,.34,.96,1.31,pi/2),range(1,70)):
        f = np.array([cos(t),sin(t)]) if k%2 else np.array([1.,0.])
        e = float(abs(reflected(t,k,(slice(None),0))-f*cos(t*k)).max())
        err = max(err,e)
    need(err<5e-13)
    rows = [laplace(r) for r in (1,2,5,10,16,31,48)]
    bits = exact(512)
    print(json.dumps(dict(status="PASS",polynomial_N=512,max_coefficient_bits=bits,
          plane_matrices=414,plane_error=err,dense_count=n,dense_error=d,
          columns=["R","sites","N","two_pass_cost","dyadic_norm","heat_norm",
                   "two_pass_bound","sine_error"],rows=rows),indent=2))


if __name__=="__main__":
    main()
