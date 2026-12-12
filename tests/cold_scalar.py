"""Two convergent sums for the periodic massive scalar comparison.

The continuum limit at each fixed P has already been taken. All reported
enclosures use Arb. This model tests the exponent, not a Yang--Mills input.
"""
from collections import Counter
from functools import lru_cache
from flint import arb as A,ctx
import json


def need(test,label):
    if not test:
        raise ArithmeticError(label)


@lru_cache(None)
def radii(M):
    # Multiplicities of |v|^2 with |v|_infinity <= M.
    vals=Counter({0:1})
    for _ in range(3):
        c=Counter()
        for n,w in vals.items():
            for k in range(M+1):
                c[n+k*k]+=w*(1 if k==0 else 2)
        vals=c
    need(sum(vals.values())==(2*M+1)**3,"shells")
    return vals


def widen(x,error):
    need(error>0,"positive error")
    return x+A(0,error.upper())


def direct(P,s):
    m=A(2).log()
    q=(-2*A.pi()*s/P).exp()
    H=1
    while not q**H < A(2)**-96:
        H+=1
    weight=(2*A.pi()/P)**2
    v=sum(2*w*((-s*(m*m+weight*n).sqrt()).exp()).atanh()
          for n,w in radii(H-1).items())
    # For a cube shell h, there are exactly 24h^2+2 vectors.
    z=q**H
    b=q/(1-q)
    poly=24*(H*H+2*H*b+b*(1+2*b))+2
    error=2*z/(1-q)*poly/(1-z*z)
    return widen(v,error)


def poisson(j,r):
    P=2**j
    m,pi=A(2).log(),A.pi()
    s=r*j
    H=(s+108+P-1)//P
    need(H>=1,"Poisson cutoff")
    K=m*P*H
    e=26*(pi/(2*K)).sqrt()*(2/K-K).exp()/P**2/(1-A(2)**(-P))
    pref=P**3*m*m*s/(pi*pi)
    def term(l):
        y=0
        for n,w in radii(H-1).items():
            R2=(l*s)**2+P**2*n
            y+=w*(m*A(R2).sqrt()).bessel_k(2)/R2
        return pref*widen(y,e)
    base=term(1)
    result=base
    L=1
    while (L+1)*s<106:
        L+=2
        result+=term(L)
    q=A(2)**(-s)
    return widen(result,base*q**(L+1)/((L+2)*(1-q*q)))


def main():
    ctx.prec=166
    out=[]
    cross=0
    for j in (5,6,7,8,12,16,24,32,64,128):
        for r in (2,3,4):
            A1=poisson(j,r)
            need(A1>0 and A1.rad()/A1<A("1e-20"),"Poisson precision")
            if j<=7:
                val=direct(2**j,r*j)
                need(val.overlaps(A1) and val.rad()/val<A("1e-18"),"direct check")
                cross+=1
            rho=2*A(2)**((3-r)*j)*(A(2).log()/(2*A.pi()*(r*j)))**(A(3)/2)
            normalized=A1/rho
            need(normalized>1 and (j<32 or normalized< A("1.05")),"profile")
            out.append(dict(j=j,r=r,log_ratio=A1.str(17),
                            relative_to_leading=normalized.str(14)))
    print(json.dumps(dict(status="PASS",mass="log 2",precision=ctx.prec,
                         direct_comparisons=cross,estimates=out),indent=2))


if __name__=="__main__":
    main()
