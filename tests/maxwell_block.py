"""Check the periodic Maxwell reference for smooth averages of six faces."""
from itertools import combinations,product
import json
import numpy as np


def check(b):
    if not b:
        raise ArithmeticError("periodic Maxwell comparison")


def bump(L,t):
    x=np.minimum(np.arange(L),L-np.arange(L))
    v=np.exp(-x*x/np.maximum(1,t*t-x*x))*(x<t)
    return v/np.linalg.norm(v)


def spectral(L,t):
    v=bump(L,t)
    p=abs(np.fft.fft(v))**2/L
    q=abs(1-np.exp(2j*np.pi*np.arange(L)/L))**2
    pair=(q[:,None]+q[None,:]).ravel()
    w=(p[:,None]*p[None,:]).ravel()
    den=pair[:,None]+pair[None,:]
    den[0,0]=1.
    direct=float(np.sum((w*pair)[:,None]*w[None,:]/den))
    cross=.5*(1-p[0]**4)
    check(abs(cross-direct)<3e-14 and abs(p.sum()-1)<2e-14)
    return direct


def dense(L,t):
    # Independent real-space pseudoinverse and translated face coefficients.
    coords=list(product(range(L),repeat=4))
    v=bump(L,t)
    W=np.prod(v[np.array(coords)],axis=1)
    check(abs(np.sum(W*W)-1)<1e-13)
    I=np.eye(len(W))
    G=[I-np.roll(I.reshape((L,L,L,L,-1)),-1,axis=k).reshape(I.shape) for k in range(4)]
    lap=sum(a.T @ a for a in G)
    # Lift the constant eigenvector before inversion and then remove it.
    mean=np.ones_like(I)/len(W)
    inverse=np.linalg.inv(lap+mean)-mean
    projected=[]
    for i,j in combinations(range(4),2):
        u=np.zeros((4,len(W)))
        u[i]=W @ G[j]
        u[j]=-W @ G[i]
        check(abs(sum(A.T @ x for A,x in zip(G,u))).max()<2e-15)
        projected.append(u)
    vals=np.array(projected)
    cov=np.einsum("abi,dbi->ad",vals @ inverse,vals)
    target=spectral(L,t)
    diff=float(abs(cov.diagonal()-target).max())
    check(diff<1e-12 and float(np.linalg.eigvalsh(cov)[0])>0)
    return dict(L=L,t=t,diagonal=target,maximum_error=diff,
                max_cross=float(abs(cov-np.diag(cov.diagonal())).max()))


if __name__=="__main__":
    rows=[dense(4,t) for t in [1,2]]
    print(json.dumps(dict(status="PASS",dense=rows,periodic=[
            [L,t,spectral(L,t)] for L in [16,32,64] for t in [1,2,3,4]]),
            indent=2,allow_nan=False))
