"""Check the plaquette Hessian with moving axes by exact Taylor products.

Each exponential contains epsilon times a link fluctuation, a common
rotation t, or its correction t*epsilon. Coefficients are represented by
integer matrices after multiplication by (i+j)! in bidegree (i,j).
"""
from math import comb
from pathlib import Path
import runpy
import json
import numpy as np

op=runpy.run_path(str(Path(__file__).with_name("mass_hessian.py")))
sample,br,dot=op["sample"],op["bracket"],op["dot"]


def need(b):
    if not b:
        raise ArithmeticError("mixed Wilson Hessian identity")


def exp_series(A,B,C):
    # exp(epsilon*A + t*B + epsilon*t*C)
    I=np.eye(len(A),dtype=object)
    out={(0,0):I}
    power=out.copy()
    from math import factorial
    for n in range(1,5):
        new={}
        for (i,j),p in power.items():
            for a,b,z in [(1,0,A),(0,1,B),(1,1,C)]:
                u,v=i+a,j+b
                if u<=2 and v<=2:
                    new[u,v]=new.get((u,v),0)+p @ z
        for (i,j),p in new.items():
            out[i,j]=out.get((i,j),0)+(factorial(i+j)//factorial(n))*p
        power=new
    return out


def product(P,Q):
    z={}
    for (i,j),p in P.items():
        for (a,b),q in Q.items():
            t=i+a,j+b
            if max(t)<=2:
                z[t]=z.get(t,0)+comb(i+j+a+b,i+j)*(p @ q)
    return z


def direct(A,X,W):
    I=np.eye(len(X),dtype=object)
    zero=0*X
    T={(0,0):I}
    for i in range(4):
        z=X if i in (0,2) else zero
        if i<2:
            T=product(product(T,exp_series(zero,z,W[i])),exp_series(A[i],zero,zero))
        else:
            T=product(product(T,exp_series(-A[i],zero,zero)),exp_series(zero,-z,-W[i]))
    need(int(np.trace(T[0,2]))==int(np.trace(T[1,2]))==0)
    c=-int(np.trace(T[2,2]))
    need(c%12==0)
    return c//12


def check(kind,n,rng,reps):
    rows=[]
    for _ in range(reps):
        A=[sample(rng,n,kind) for j in range(4)]
        X=sample(rng,n,kind)
        # Independent corrections on all links, including transverse links.
        W=[sample(rng,n,kind) for j in range(4)]
        exact=direct(A,X,W)
        F=A[0]+A[1]-A[2]-A[3]
        a=W[0]-W[2]+br(X,F+A[3])
        curl=a+W[1]-W[3]
        m=dot(curl,curl)
        cross=dot(br(X,a+2*W[1]),F)
        need(exact==m+cross)
        # Gauge covariance of the leading functional with Dg=g'.
        g=[sample(rng,n,kind) for j in range(4)]
        left=[0,1,3,0]
        right=[1,2,2,3]
        alt=[z+g[i]-g[j] for z,i,j in zip(A,left,right)]
        hat=W.copy()
        for i in (0,2):
            hat[i]=W[i]-br(X,g[left[i]])
        need(exact==direct(alt,X,hat))
        wrong=dot(br(X,a-2*W[1]),F)
        rows.append([int(exact!=m),int(exact!=m+wrong),int(exact!=m-cross),abs(exact)])
    z=np.array(rows)
    if kind=="torus":
        need(z[:,:3].max()==0)
    else:
        need(z[:,:3].min(axis=0).min()>=0 and z[:,:3].sum(axis=0).min()>reps//2)
    return dict(group=kind,n=n,cases=reps,gauge_checks=reps,
                rejected=z[:,:3].sum(axis=0).tolist(),abs_max=int(z[:,3].max()))


if __name__=="__main__":
    rng=np.random.default_rng(684137)
    print(json.dumps(dict(status="PASS",variants=["omit","wrong_transverse","negate"],
                  rows=[check(s,k,rng,48) for s,k in
                        [("su",2),("su",3),("so",4),("torus",3)]]),indent=2))
