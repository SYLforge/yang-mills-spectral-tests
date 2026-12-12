"""Generate bounded coefficients for a three-color angular check.

The table is scratch data. Use the accompanying Rust program to replay
the covering and matrix inequalities. Requires Python 3.12 only.
"""
from fractions import Fraction as Q
from math import comb, factorial, ldexp
from functools import lru_cache
from pathlib import Path
import argparse
import json
import struct


def need(c,s):
    if not c:
        raise ArithmeticError(s)


def exp_tail(r,n):
    z=Q(r)
    need(0<=z<n+2,"domain of geometric tail")
    return z**(n+1)/factorial(n+1)/(1-z/(n+2))


def tensor(power):
    # Highest weights for the product with (chi_3 + chi_3bar) / 6.
    out={}
    for (a,b),q in power.items():
        for da,db in ((1,0),(-1,1),(0,-1),(0,1),(1,-1),(-1,0)):
            i,j=a+da,b+db
            if i>=0 and j>=0:
                out[i,j]=out.get((i,j),Q(0))+q/6
    return out


def dim(a,b):
    return (a+1)*(b+1)*(a+b+2)//2


def coeff(poly):
    raw={(0,0):Q(1)}
    all_terms={}
    for c in poly:
        for k,w in raw.items():
            all_terms[k]=all_terms.get(k,Q(0))+w*c
        raw=tensor(raw)
    need(sum(dim(*k)*v for k,v in all_terms.items())==sum(poly),"dimension")
    return {k:v/dim(*k) for k,v in all_terms.items()}


def spectral(beta):
    n=20
    tail=exp_tail(beta,n)
    p=[beta**j/factorial(j) for j in range(n+1)]
    b=coeff(p)
    c0,c1=b[0,0],b[1,0]
    need(c1==b[0,1],"dual")
    p[0]-=c0
    p[1]-=18*c1
    high=coeff(p)
    need(all(x>=0 for x in high.values()),"positive tail")
    norm=sum(p)  # positive kernel operator in the sense of quadratic forms
    need(norm>0,"nonzero high kernel")
    squared=[Q(0)]*(2*n+1)
    for j,u in enumerate(p):
        for k,v in enumerate(p):
            squared[j+k]+=u*v
    f=coeff(squared)
    need(sum(dim(*k)**2*q*q for k,q in high.items())==f[0,0],"Parseval")
    dh=20*tail
    err=dh*(2*norm+dh)
    return (c0+tail,6*(c1+tail),max(high.values())+dh,f[0,0]+err,
            max(v for k,v in f.items() if k!=(0,0))+err)


def moment(v,t):
    return diag(*sorted(v,reverse=True),t)


@lru_cache(None)
def diag(i,j,k,t):
    # E[prod |U_aa|^(2*v_a) * (U_11 U_22 U_33)^t].
    # Contract columns two and three first, then integrate a simplex.
    result=Q(0)
    for l in range(min(j,k)+1):
        a,b=j-l,k-l
        numer=factorial(j+t)*factorial(j)*factorial(k)*factorial(k+t)
        denom=factorial(j+k+t+1)*factorial(a)*factorial(b)*factorial(l+t)*factorial(l)
        count=0
        for p in range(a+1):
            for q in range(b+1):
                count+=2*comb(a,p)*comb(b,q)*factorial(i+t+l+a+b-p-q)*factorial(p)*factorial(q)
        result+=Q(numer*count,denom*factorial(i+j+k+t-l+2))
    return result


def dyadic(a,b):
    # For a/b > 0, form two exact binary64 numbers by integer division.
    need(a>0 and b>0,"positive coefficient")
    d=52+b.bit_length()-a.bit_length()
    need(0<=d<1000,"range")
    f=(a<<d)//b
    need(2**51<=f<2**53,"significand")
    return ldexp(f,-d),ldexp(f+1,-d)


def ball(x):
    return struct.pack("<dd",*dyadic(x.numerator,x.denominator))


def words():
    yield (),()
    for i in range(3):
        yield (i,),()
    for i in range(3):
        for j in range(i,3):
            yield (i,j),()
    for i in range(3):
        for j in range(i,3):
            yield (i,),(j,)


def emit_group(out,n):
    f=[factorial(i) for i in range(n+4)]
    count=0
    for plus,minus in words():
        for t in range(-n-3,n+4):
            d=[t-plus.count(i)+minus.count(i) for i in range(3)]
            degree=(n-sum(map(abs,d)))//2
            if degree<0:
                continue
            small=[min(plus.count(i)+max(d[i],0),minus.count(i)+max(-d[i],0))
                   for i in range(3)]
            out.write(struct.pack("<iiii",*d,degree))
            v=[[f[j]*f[j+abs(r)] for j in range(degree+1)] for r in d]
            for i in range(degree,-1,-1):
                for j in range(degree-i,-1,-1):
                    denom=v[0][i]*v[1][j]
                    for k in range(degree-i-j,-1,-1):
                        row=(i+small[0],j+small[1],k+small[2])
                        c=moment(row,abs(t))
                        out.write(struct.pack("<dd",*dyadic(c.numerator,c.denominator*denom*v[2][k])))
                        count+=1
        out.write(struct.pack("<iiii",0,0,0,-1))
    return count


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    beta=Q(6,5)
    spec=spectral(beta)
    need(all(diag(a,0,0,0)==Q(2,(a+1)*(a+2)) for a in range(25)),"first coordinate")
    need(moment([1,1,0],0)==Q(1,8) and moment([0,0,0],1)==Q(1,6),"Haar checks")
    counts={}
    with args.output.open("xb") as out:
        out.write(b"SU3grid1")
        for x in (beta,*spec):
            out.write(ball(x))
        for r in range(2,17,2):
            n=12+3*r
            bound=exp_tail(r,n)
            need(bound<Q(1,10**7),"truncation")
            out.write(struct.pack("<i",n))
            out.write(ball(bound))
            counts[n]=emit_group(out,n)
    print(json.dumps(dict(status="PASS",beta=str(beta),coefficients=counts,
                          spectral_upper_for_display=[float(q) for q in spec]),indent=2))


if __name__=="__main__":
    main()
