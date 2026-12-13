"""Independent numerical checks of finite-window covariance and spin fitting.

The finite frequency sums and Gaussian arrays in this file are diagnostics.
The separate adjoint_constants.py file encloses the infinite-volume constants.
"""
import json
import numpy as np


def need(ok):
    if not ok:
        raise ArithmeticError("face covariance")


def modes(L,M):
    """Sample a three-dimensional momentum grid. Use a finite time circle."""
    a = np.exp(2j*np.pi*np.arange(L)/L)-1
    d = np.stack(np.broadcast_arrays(a[:,None,None],a[None,:,None],a[None,None,:]),-1)
    h = np.sum(abs(d)**2,axis=-1)
    kernels = []
    for t in (0,1):
        A = np.zeros_like(h)
        for j in range(M):
            lam = 4*np.sin(np.pi*j/M)**2
            A += np.divide(np.cos(2*np.pi*j*t/M),h+lam,
                            out=np.zeros_like(h),where=(h+lam)>0)
        kernels.append(A/M)
    # Cross product with the forward gradient. Curl curl* has rank two.
    z = np.zeros_like(h)
    x,y,t = np.moveaxis(d,-1,0)
    rot = np.stack([z,-t,y,t,z,-x,-y,x,z],-1).reshape((*h.shape,3,3))
    B = rot @ np.swapaxes(rot.conj(),-1,-2)
    need(abs(B@B-h[...,None,None]*B).max()<1e-12)
    return np.array([B*k[...,None,None] for k in kernels])


def windows(L,M,widths):
    modes4 = modes(L,M)
    A = np.fft.ifftn(modes4,axes=(1,2,3))
    need(abs(A.imag).max()<1e-12)
    A = A.real
    c = np.trace(A[1,0,0,0])/3
    whole = np.sum(abs(modes4)**2,axis=(-1,-2)).mean(axis=(1,2,3))/9
    gram = np.sum(A*A,axis=(-1,-2))/9
    need(abs(whole-gram.sum(axis=(1,2,3))).max()<2e-13)
    values = {}
    for width in widths:
        t = np.arange(-width+1,width)
        v = 1-np.abs(t)/width
        cov = gram[:,t[:,None,None],t[None,:,None],t[None,None,:]]
        W = (cov*v[:,None,None]*v[None,:,None]*v[None,None,:]).sum(axis=(1,2,3))
        need(W[0]>W[1]>0)
        values[width] = W
    return A,c,values


def compact(A,b):
    """Build the full two-time covariance on one b-cube."""
    x = np.indices((b,b,b)).reshape(3,-1).T
    d = x[:,None,:]-x[None,:,:]
    y = []
    for G in A:
        k = G[tuple(d.transpose(2,0,1))]
        y.append(k.transpose(0,2,1,3).reshape(len(x)*3,-1))
    x,z = y
    H = np.block([[x,z],[z,x]])
    need(abs(H-H.T).max()<1e-12)
    return H


def independent(H,b,c,W):
    """Use complete quadratic forms, then Gaussian sampling in dense coordinates."""
    K = b**3
    n = 3*K
    C = np.kron(np.eye(3),H)
    A = []
    for i,j in [(0,1),(1,0),(0,0),(2,2)]:
        D = np.zeros_like(C)
        row,col = 2*i*n, (2*j+1)*n
        D[row:row+n,col:col+n] = np.eye(n)/(3*K)
        A.append((D+D.T)*.5)
    V = np.array(A)@C
    need(np.max(abs(np.trace(V,axis1=1,axis2=2)-np.array([0,0,c,c])))<1e-12)
    true = np.array([[*W,0.,0.],[W[1],W[0],0.,0.],
                     [0.,0.,sum(W),0.],[0.,0.,0.,sum(W)]])
    err = float(abs(2*K*np.einsum("aij,bji->ab",V,V)-true).max())
    need(err<1e-12)
    val,U = np.linalg.eigh(H)
    need(val.min()>-1e-12)
    root = U*np.sqrt(np.maximum(0,val))
    rng = np.random.default_rng(30041+b)
    x = rng.normal(size=(32768,3,len(val)))@root.T
    Y = x[...,:n]@x[...,n:].transpose(0,2,1)/n
    s = Y[:,0,1]-Y[:,1,0]
    ratio = K*np.mean(s*s)/(2*(W[0]-W[1]))
    need(abs(ratio-1)<.06)
    return err,float(ratio)


def run():
    A,c,V = windows(12,8,[1,2,4,6])
    sizes = {b:independent(compact(A,b),b,c,V[b]) for b in (1,2)}
    _,d,W = windows(48,48,[1,2,4,8,12,16,24])
    need(abs(d-0.068874745840504)<5e-6)
    t = [[b,float(a),float(v),float((a-v)/(2*d*d))]
         for b,(a,v) in W.items()]
    need(abs(t[-1][-1]-13.1191832)<.4)
    return dict(status="PASS",small_L_M=[12,8],small_cross=float(c),
                trace_error_and_skew_ratio=sizes,L_M=[48,48],cross=float(d),
                columns=["side","direct","exchanged","component_variance"],rows=t)


if __name__=="__main__":
    print(json.dumps(run(),indent=2,allow_nan=False))
