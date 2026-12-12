"""Independent verification of the SU(3) table from Schur orthogonality.

Read a fresh table produced by su3_tables.py at beta=6/5. This file
does not import the generator. Coefficients are compared exactly.
"""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from collections import defaultdict
import struct
import sys
import json


def check(x,msg):
    if not x:
        raise ArithmeticError(msg)


class Enclosures:
    def __init__(self,path):
        self.data=path.read_bytes()
        self.offset=8
        check(self.data[:8]==b"SU3grid1","header")
        self.count=0

    def words(self,fmt):
        a=struct.unpack_from("<"+fmt,self.data,self.offset)
        self.offset+=struct.calcsize("<"+fmt)
        return a

    def has(self,a,b=1):
        x,y=self.words("dd")
        u,v=x.as_integer_ratio()
        p,q=y.as_integer_ratio()
        check(u*b<=v*a and p*b>=q*a and 0<x<=y,"bad dyadic bound")
        self.count+=1


def scalePoly(a):
    d=1
    from math import gcd
    for x in a:
        d=d*x.denominator//gcd(d,x.denominator)
    return d,[x.numerator*(d//x.denominator) for x in a]


def expansion(a):
    # Weyl alternant in x,y with z=1/(xy), multiplied by the
    # polynomial in (x+y+z+their inverses)/6.
    base=defaultdict(int)
    for perm in permutations((2,1,0)):
        perm_inv=sum(perm[j]>perm[i] for i in range(3) for j in range(i+1,3))
        base[perm[0]-perm[2],perm[1]-perm[2]]=(-1)**perm_inv
    d,numer=scalePoly(a)
    t={}
    mul=1
    for val in numer[::-1]:
        b=defaultdict(int)
        for (i,j),x in t.items():
            for s,h in ((1,0),(0,1),(-1,-1),(-1,0),(0,-1),(1,1)):
                b[i+s,j+h]+=x
        for pair,x in base.items():
            b[pair]+=6*val*x*mul
        t=b
        mul*=6
    return {(i-j-1,j-1):Q(2*x,d*mul*(i-j)*i*j)
            for (i,j),x in t.items() if i>j>0}


def error(t,n):
    return t**(n+1)*(n+2)/((n+2-t)*factorial(n+1))


def spectrum(balls):
    b=Q(6,5)
    p=[b**j/factorial(j) for j in range(21)]
    a=expansion(p)
    tail=error(b,20)
    c0=a[0,0]
    c=a[1,0]
    p[0]-=c0
    p[1]-=18*c
    arr=expansion(p)
    q=[sum(p[j]*p[n-j] for j in range(max(0,n-20),min(n,20)+1))
       for n in range(41)]
    squares=expansion(q)
    dm=20*tail
    r=dm*(2*sum(p)+dm)
    for x in [b,c0+tail,6*(c+tail),max(arr.values())+dm,squares.pop((0,0))+r,
              max(squares.values())+r]:
        balls.has(x.numerator,x.denominator)


def shapes(s):
    for c in range(s//3+1):
        for b in range(c,(s-c)//2+1):
            yield (s-b-c,b,c)


def hook(p):
    i,j,k=p
    return Q(factorial(i+2)*factorial(j+1)*factorial(k),
             (i-j+1)*(i-k+2)*(j-k+1))


@lru_cache(None)
def diagonal(x,y,z,t):
    # Kostka number from the middle row of a GL(3) interlacing pattern.
    ans=Q(0)
    for i,j,k in shapes(x+y+z):
        lo=max(j,x,y,x+y-j)
        hi=min(i,x+y-k)
        if hi<lo:
            continue
        d=(i-j+1)*(i-k+2)*(j-k+1)//2
        ans+=(hi-lo+1)/(d*hook((i,j,k))*hook((i+t,j+t,k+t)))
    for n in (x,y,z):
        ans*=factorial(n)*factorial(n+t)
    return ans


def indices():
    yield (0,0,0),(0,0,0)
    for i in range(3):
        yield tuple(int(i==a) for a in range(3)),(0,0,0)
    for bar in (False,True):
        for i in range(3):
            for j in range(i,3):
                yield (tuple(int(i==a)+int(not bar and j==a) for a in range(3)),
                       tuple(int(bar and j==a) for a in range(3)))


def table(src,n):
    f=[factorial(i) for i in range(n+4)]
    old=src.count
    for left,right in indices():
        support=set()
        for t in range(-n-4,n+5):
            dif=tuple(t-r+s for r,s in zip(left,right))
            if sum(map(abs,dif))<=n:
                support.add(dif)
        while True:
            u,v,w,k=src.words("iiii")
            if k<0:
                break
            d=(u,v,w)
            check(d in support and 2*k<=n-sum(map(abs,d))<2*k+2,"exponents")
            support.remove(d)
            common=u+left[0]-right[0]
            r=abs(common)
            add=[max(0,j)+h-max(common,0) for j,h in zip(d,left)]
            weights=[[f[i]*f[i+abs(v)] for i in range(k+1)] for v in d]
            # Traverse the recorded simplex in reverse lexicographic order.
            for i in reversed(range(k+1)):
                for j in reversed(range(k-i+1)):
                    s=weights[0][i]*weights[1][j]
                    for l in reversed(range(k-i-j+1)):
                        p=sorted((add[0]+i,add[1]+j,add[2]+l))
                        q=diagonal(*p,r)
                        src.has(q.numerator,q.denominator*s*weights[2][l])
        check(not support,"missing term")
    return src.count-old


def main():
    src=Enclosures(Path(sys.argv[1]))
    spectrum(src)
    rows={}
    for r in (2,4,6,8,10,12,14,16):
        n,=src.words("i")
        check(n==12+3*r,"Taylor order")
        e=error(Q(r),n)
        src.has(e.numerator,e.denominator)
        rows[n]=table(src,n)
    check(src.offset==len(src.data),"trailing bytes")
    print(json.dumps(dict(status="PASS",diagonal_moments=diagonal.cache_info().currsize,
                          coefficients=sum(rows.values()),orders=rows),indent=2))


if __name__=="__main__":
    main()
