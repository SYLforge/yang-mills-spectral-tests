"""The Haar divergence term in the score identity on a single SU(2) link.

Compare 65 Taylor coefficients of UNnormalized weighted integrals. The
right-invariant generator uses a quaternion basis with [i,j] = 2k.
The projection of a uniform unit quaternion onto its real coordinate a
has even moments Catalan(j)/4**j and zero odd moments.
"""
from math import comb
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json


@lru_cache(None)
def moment(n):
    if n%2:
        return F(0)
    j=n//2
    return F(comb(2*j,j),(j+1)*4**j)


def poly(*a):
    return [F(x) for x in a]


def add(*a):
    z=[F(0)]*max(map(len,a))
    for x in a:
        for i,b in enumerate(x):
            z[i]+=b
    return z


def prod(*a):
    z=poly(1)
    for x in a:
        if isinstance(x,(int,F)):
            x=poly(x)
        v=[F(0)]*(len(z)+len(x)-1)
        for i,b in enumerate(z):
            for j,c in enumerate(x):
                v[i+j]+=b*c
        z=v
    return z


def coeff(p,n,k):
    # n-th derivative at zero of kappa^k exp(kappa*a) times polynomial p.
    if k>n:
        return F(0)
    m=1
    for j in range(k):
        m*=n-j
    return m*sum(c*moment(i+n-k) for i,c in enumerate(p))


def run(lam,phi):
    # V(q)=phi(a)*(lam*X+Ad_q X). D=dV in moving coordinates.
    a=poly(0,1)
    s=poly(1,0,-1)                   # |Im q|^2
    w=poly(F(-1,3),0,F(4,3))         # conditional mean of <Ad_q X,X>
    f=add(poly(lam*lam+1),prod(2*lam,w))
    h=prod(s,F((lam+1)**2,3))
    d=[i*phi[i] for i in range(1,len(phi))] or poly(0)
    score=[prod(h,d,d),prod(2,h,d,phi),prod(h,phi,phi)]
    hessian=prod(a,phi,phi,f)
    tr2=add(prod(-8,phi,phi),prod(F(-16*lam,3),a,s,d,phi),prod(h,d,d))
    bracket=prod(8,phi,phi,add(poly(1),prod(lam,w)))
    failures=0
    for n in range(65):
        lhs=sum(coeff(u,n,i) for i,u in enumerate(score))
        rhs=coeff(hessian,n,1)+coeff(tr2,n,0)+coeff(bracket,n,0)
        if lhs!=rhs:
            raise ArithmeticError((n,lam,phi,lhs-rhs))
        failures+=int(lhs!=rhs-2*coeff(bracket,n,0))
    return failures


if __name__=="__main__":
    choices=list(product([-3,-1,0,1,2],[poly(1),poly(0,1),poly(1,2,-1),poly(0,1,-1,3)]))
    counts=[run(lam,phi) for lam,phi in choices]
    if sum(counts)<500:
        raise ArithmeticError("bracket sign control")
    print(json.dumps(dict(status="PASS",fields=len(counts),coefficients=len(counts)*65,
                          opposite_sign_rejections=sum(counts),by_field=counts),indent=2))
