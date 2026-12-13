"""Independent finite-frequency check of the two-copy decomposition.

The linear model has one longitudinal variance in each copy. The transverse
component is shared. Zero spatial frequency is omitted before averaging.
"""
import json
import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("two-copy projector")


def check(n):
    z = np.exp(2j*np.pi*np.arange(n)/n)-1
    p = np.stack(np.broadcast_arrays(z[:,None,None],z[None,:,None],z[None,None,:]),-1)
    p = p.reshape((-1,3))[1:]
    s = (abs(p)**2).sum(axis=1)
    P = p[:,:,None]*p[:,None,:].conj()/s[:,None,None]
    eye = np.eye(3)
    Q = eye-P
    sig = s[:,None,None]
    # Cross product in exterior coordinates xy, xz and yz.
    x,y,t = p.T
    u = np.zeros_like(x)
    D = np.stack([-y,x,u,-t,u,x,u,-t,y],-1).reshape((-1,3,3))
    star = D.conj().transpose(0,2,1)
    lam = np.sqrt(s*(s+4))
    H0 = 1/lam
    H1 = (s+2-lam)*H0/2
    # Spatial fields at times 0,1 have cross kernel H1.
    K = (H0-H1)[:,None,None]
    # Temporal-spatial variance from independent bare edge directions.
    S = sig*P*H0[:,None,None]+2*K*eye
    mean = 2*K*Q
    J = (2*(H0+H1))[:,None,None]*Q
    err = max(float(np.max(abs(A))) for A in
              (P@P-P,star@D-sig*Q,S-mean-P,D@(S-mean)))
    require(err<4e-14)
    def avg(A):
        return float(np.trace(A,axis1=1,axis2=2).real.mean())
    require(abs(avg(S)-avg(mean)-1)<1e-12)
    # Check the finite kernels in the same orientation conventions.
    terms = []
    for j in (1,2,4,8,16,32,64,128,256):
        low = (1-s/12)**j
        poly = ((1-low)/s)[:,None,None]
        long = poly*sig*P
        curl = poly*(star@D)
        require(np.max(abs(curl+long+low[:,None,None]*eye-eye))<2e-14)
        terms.append([j,avg(curl@S),avg(long@mean),avg(low[:,None,None]**2*S)])
    require(all(abs(r[2])<2e-14 for r in terms))
    require(0<=terms[-1][-1]<.002)
    B = avg(J)/4 + (avg(S)-(2*avg(S)+2*avg(mean)))/12 + 1/12
    return dict(n=n,checked_modes=len(p),defect=err,
                total=avg(S),shared=avg(mean),twice_sum=2*avg(S)+2*avg(mean),
                J_transverse=avg(J),conditional_coefficient=B,filters=terms)


if __name__=="__main__":
    table = [check(n) for n in (8,16,32,48)]
    require(abs(table[-1]["shared"]-.5)<1e-4)
    require(abs(table[-1]["conditional_coefficient"]-(2*.1549333902310609-.25))<3e-4)
    print(json.dumps(dict(status="PASS",filter_columns=["j","curl","long_cross",
                    "low_square"],rows=table),indent=2))
