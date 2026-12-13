"""Verify the rational inequalities passed to both Rust walk checks.

Use a longer Bessel polynomial and simplex sums with factorial moments.
The choices of edge factors and the encoded rows are read from the generator.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial as fac
from pathlib import Path
import json
import runpy


def check(c,where):
    if not c:
        raise ArithmeticError(where)


def independent(b):
    # Sixth power by two successive squarings and a final product.
    def convolve(a,c):
        return [sum(a[i]*c[j-i] for i in range(max(0,j+1-len(c)),min(len(a),j+1)))
                for j in range(len(a)+len(c)-1)]
    p=[b**(2*j)/(4**j*fac(j)*fac(j+1)) for j in range(19)]
    t=2*b**38/(4**19*fac(19)*fac(20))
    def sixth(u):
        y=convolve(u,u)
        return convolve(y,convolve(y,y))
    lower=sixth(p)
    upper=sixth([1+t,*p[1:]])
    @lru_cache(None)
    def integral(i,j):
        weights=[Q(fac(m+1)**2*fac(i+1)*fac(j+1),fac(m+i+1)*fac(m+j+1))
                 for m in range(len(lower))]
        return tuple(sum(a*b for a,b in zip(x,weights)) for x in (lower,upper))
    return integral


def validate(b,z,k,l,g,raw):
    check(5*b*b<4 and z>1 and k in (7,9,11) and l in (1,3),"input")
    w=iter(map(int,raw.split()))
    check(next(w)==k and next(w)==l,"header")
    V=independent(b)
    n=(k+1)//2
    checks=0
    for i in range(l+1):
        for j in range(l+1):
            e=g[i][j]
            check(g[j][i]==e and 0<e<=1,"Gram symmetry")
            if i==j:
                check(e==1,"diagonal")
            else:
                check(e**12*V(i,i)[0]*V(j,j)[0]>=V(i,j)[1]**2,"clipped factor")
            checks+=1
    a=[g[min(i+1,l)][0]/g[i][0] for i in range(l+1)]
    def envelope(i,j):
        vals=[]
        for p in range(i,l+1):
            for r in range(j+1):
                vals.append(g[min(l,p+1)][r]/g[p][r]/a[p])
        return max(vals)
    def read():
        return Q(next(w),10**8)
    for i in range(l+1):
        delta=read()
        check(0<=delta<1,"hidden loss")
        for j in range(l+1):
            check(read()>=envelope(i,j),"vertex bound")
            if j<l:
                check((1-delta)*envelope(i,j+1)<=envelope(i,j),"one hidden visit")
            checks+=1
    bound=[Q(1)]*3
    for i in range(n+1):
        for j,u in enumerate((z,1/z,Q(1))):
            b0=read()
            check(0<b0<=bound[j],"decreasing arrival weight")
            bound[j]=b0
            q=(b*u*a[min(l,i)]**6/(4+2*i))**2
            if i<n:
                check(q*V(i+1,i+1)[1]<=b0**2*V(i,i)[0],"visit moment")
            else:
                check(q<=b0*b0,"all longer visits")
            checks+=1
    check(next(w,None) is None,"end of data")
    return checks


def main():
    gen=runpy.run_path(str(Path(__file__).with_name("wires.py")))
    counts=[]
    for beta,exp_m,k,l in gen["CASES"]:
        b,z=Q(beta),Q(exp_m)
        g=gen["setup"](b,l)[0]
        counts.append(validate(b,z,k,l,g,gen["inp"](b,z,k,l)))
    print(json.dumps(dict(status="PASS",cases=len(counts),entries=sum(counts),
                          Bessel_degree_in_squared_radius=18),indent=2))


if __name__=="__main__":
    main()
