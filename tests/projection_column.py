"""SU(3) projection derivative and cardinal smooth-weight decomposition."""
from fractions import Fraction as Q
from itertools import product
import json
import numpy as np


def need(ok):
    if not ok:
        raise ArithmeticError("normal component or interpolation")


def star(a):
    return a.conj().T


def polar(a):
    x,v,y=np.linalg.svd(a)
    p=x @ y
    # For these inputs even the unrestricted nearest unitary has det one.
    need(abs(np.linalg.det(p)-1.)<2e-13 and v.min()>.25)
    return p


def example():
    z=1j*np.diag([1.,1.,-2.])
    h=np.zeros((3,3))
    h[0,1]=1.
    h[1,0]=-1.
    u=z @ h
    need(float(abs(u-star(u)).max())==0. and float(abs(z @ h-h @ z).max())==0.)
    rng=np.random.default_rng(46329)
    def unit():
        q,_=np.linalg.qr(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)))
        q[:,2]/=np.linalg.det(q)
        return q
    err=0.
    gap=[]
    for d in [-.5,-.25,-.125,0.,.125,.25,.5]:
        a=np.diag([1+d,1-d,1])
        expected=-1j*d*abs(h)
        x,y=unit(),unit()
        def p(k):
            return star(x) @ polar(x @ (a+k*u @ a) @ star(y)) @ y
        k=1e-5
        fd=(p(k)-p(-k))/(2*k)
        err=max(err,float(abs(fd-expected).max()))
        gap.append(float(abs(fd).max()))
    need(err<1e-9 and sum(q>1.e-3 for q in gap)==6)
    return dict(fd_error=err,omitting_normal_detected=6)


def smooth(a):
    u=abs(a)
    return Q(0) if u>=1 else 1-10*u**3+15*u**4-6*u**5


def weights(x,h):
    ans={}
    for d in product([0,1],repeat=4):
        v=tuple((k//h+j)*h for k,j in zip(x,d))
        a=Q(1)
        for p,q in zip(x,v):
            a*=smooth(Q(p-q,h))
        if a:
            ans[v]=a
    need(sum(ans.values())==1 and min(ans.values())>0)
    return ans


def interpolation():
    # Use a nonsmooth deterministic coefficient, including negative inputs.
    def c(x):
        a,b,d,e=x
        return ((a*a-2*b*d+e**3+5*d+3*a*b)%41)-20
    rng=np.random.default_rng(844046)
    sizes=[1,2,4,8,16,32]
    count=0
    pair_count=0
    for x in rng.integers(-60,61,size=(128,4)):
        x=tuple(map(int,x))
        terms=[weights(x,h) for h in sizes]
        need(terms[0]=={x:1})
        total=sum(v*c(z) for z,v in terms[-1].items())
        for j,h in enumerate(sizes[:-1]):
            a,b=terms[j:j+2]
            for y,v in a.items():
                for z,w in b.items():
                    need(max(abs(i-k) for i,k in zip(y,z))<=3*h)
                    total+=v*w*(c(y)-c(z))
                    pair_count+=1
        need(total==c(x))
        count+=1
    return dict(sizes=sizes,points=count,pairs=pair_count)


if __name__=="__main__":
    print(json.dumps(dict(status="PASS",su3=example(),cardinal=interpolation()),
                     indent=2,allow_nan=False))
