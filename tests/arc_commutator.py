"""Exact two-coordinate calculation of the weighted increment identity.

Compute the discarded squared norm by actual Gaussian moments after
applying raising operators to polynomials. The independent normal-ordered
side uses ordinary partial derivatives. Arb only enters for Gaussian
kernel weights and a counterexample to omitting the endpoint correction.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import factorial
from random import Random
from flint import arb,ctx
import json


def check(b):
    if not b:
        raise ArithmeticError("weighted polynomial increment")


def value(p,u):
    return sum(x*u[0]**i*u[1]**j for (i,j),x in p.items())


def shift(k,d,v):
    return k[0]+v*(1-d),k[1]+v*d


def adjoint(p,u,beta):
    # (D_d)* on a polynomial times the Gaussian centered at u.
    z=defaultdict(Q)
    for a,x in p.items():
        v={(0,0):x}
        for d in range(2):
            for _ in range(a[d]):
                w=defaultdict(Q)
                for k,b in v.items():
                    w[shift(k,d,1)]+=2*b
                    w[k]-=u[d]*b
                    if k[d]:
                        w[shift(k,d,-1)]-=b*k[d]/(2*beta)
                v=w
        for k,b in v.items():
            z[k]-=b
    z[0,0]+=value(p,u)
    return z


def deriv(p,u):
    v=defaultdict(Q)
    for a,x in p.items():
        for r in product(range(a[0]+1),range(a[1]+1)):
            if r==(0,0):
                continue
            z=x
            for k,h,y in zip(a,r,u):
                z*=y**(k-h)*(factorial(k)//factorial(k-h))
            v[r]+=z
    return v


def moments(c,beta):
    m=[Q(1),c]
    for i in range(1,10):
        m.append(c*m[-1]+i*m[-2]/(4*beta))
    return m


def inner(p,q,u,v,beta):
    a,b=[moments((x+y)/2,beta) for x,y in zip(u,v)]
    return sum(x*y*a[i+k]*b[j+l] for (i,j),x in p.items()
               for (k,l),y in q.items())


def ball(q):
    return arb(q.numerator)/q.denominator


def run(seed):
    rng=Random(seed)
    p=[]
    for d in (2,3,4,5):
        p.append({(i,j):Q(rng.randint(-3,3)) for i in range(d+1) for j in range(d+1-i)})
    u=[(Q(i,3),Q(i*i-1,5)) for i in range(-2,3)]
    b=[[Q(rng.randint(-5,5)) for _ in p] for _ in u]
    beta=Q(seed%9+3,4)
    def combine(c):
        x=defaultdict(Q)
        for k,f in zip(c,p):
            for a,y in f.items():
                x[a]+=k*y
        return x
    f=[combine(c) for c in b]
    z=[adjoint(y,x,beta) for y,x in zip(f,u)]
    # Normal ordering pairs the polynomial chosen at x with its derivative
    # evaluated at y, and conversely. The coefficients are held fixed.
    d=[[deriv(y,x) for x in u] for y in f]
    def pair(a,b):
        return sum(y*b.get(k,0)/(beta**sum(k)*factorial(k[0])*factorial(k[1]))
                   for k,y in a.items())
    norm=arb(0)
    envelope=arb(0)
    direct=arb(0)
    correction=arb(0)
    paired=arb(0)
    fail=0
    uncrossed=0
    for i,x in enumerate(u):
        for j,y in enumerate(u):
            v=value(f[i],x)-value(f[i],y)
            w=value(f[j],x)-value(f[j],y)
            r=inner(z[i],z[j],x,y,beta)
            g=pair(d[i][j],d[j][i])
            check(v*w==g-r)
            fail+=int(v*w!=g+r)
            uncrossed+=int(v*w!=pair(d[i][i],d[j][j])-r)
            # Product of two positive kernels. The second uses vectors (1,i).
            a=(-ball(beta*sum((s-t)**2 for s,t in zip(x,y))/2)).exp()*(1+i*j)
            norm+=a*ball(r)
            envelope+=a*ball(pair(d[i][j],d[i][j]))
            correction+=a*ball((v-w)**2/4)
            direct+=a*ball((v+w)**2/4)
            paired+=a*ball(g)
    check(norm>0 and envelope>paired and correction>0)
    check(direct < envelope+correction and (direct-paired+norm-correction).contains(0))
    return fail,uncrossed


def main():
    ctx.prec=192
    counts=[run(i) for i in range(16)]
    # Beta one, points 0 and 4. Reference masses M and 1. Z(x)=x.
    # Coefficient b is zero at zero and one at four. Normalization cancels.
    M=1000000
    off=M*arb(-8).exp()
    measured=8*off
    bare=1+off
    check(measured>7*bare and measured<8*bare)
    print(json.dumps(dict(status="PASS",families=len(counts),ordered_pairs=25*len(counts),
        wrong_sign_rejections=sum(a for a,b in counts),
        wrong_endpoint_rejections=sum(b for a,b in counts),degrees=[2,3,4,5],precision=ctx.prec,
        omitted_correction_ratio=["7","8"]),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
