"""Arithmetic for the electric-flux amplification at beta <= 3/4.

Conditional on the transfer estimate in loop_frame.py and on the
reflection and spectral arguments in the note. Rational arithmetic only.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
import json


def need(ok,label):
    if not ok:
        raise ArithmeticError(label)


D=10**48
slope=Q(3,20)
floor=Q(16,5)


def ceil(x):
    return Q(-(-D*x//1),D)


@lru_cache(None)
def exponential(y):
    # For y>=0, use small argument, then square repeatedly.
    need(0<=y<200,"exponential range")
    x=y/256
    t=z=Q(1)
    for j in range(1,33):
        t*=x/j
        z+=t
    u=z+t*x/33/(1-x/34)
    a,b=Q(D*z//1,D),ceil(u)
    for _ in range(8):
        a,b=Q(D*a*a//1,D),ceil(b*b)
    return a,b


def pos(y):
    return exponential(ceil(y))[1]


def neg(y):
    return ceil(1/exponential(y)[0])


def price(t,*sides):
    need(t>=32 and len(sides)==3 and min(sides)>=6,"section")
    return ceil(Q(21,10)*neg(floor+slope*t)*prod(max(1,Q(y,2*t)) for y in sides))


def main():
    need(2*(1+neg(slope*32))**3<Q(21,10),"long sides")
    n,x,d=32,64,Q(8)
    need(d==floor+slope*n,"starting rate")
    rows=[]
    for N,t,new in ((40,38,"9.27"),(48,52,"11.26"),(56,70,"13.78"),
                    (64,89,"16.77"),(80,111,"23.97"),(96,163,"32.88"),
                    (112,226,"43.46"),(128,299,"55.70")):
        X=N*N//16
        need(16*X==N*N and n<N<=2*n and 32<=t<x<X,"dimensions")
        a=Q(X-x,x-t)
        v=Q(N,n)
        r=ceil((1+a)**2*neg(d)+a*((1+a)*price(t,n,n,x)+price(t,n,n,X))/2)
        exponent=Q(new)/v**2+(1+1/v)*price(n,n,X,X)
        ratio=ceil(r*pos(exponent))
        need(ratio<1,"area step")
        rows.append(dict(n=n,N=N,t=t,goal=new,ratio_upper=str(ratio),display=float(ratio)))
        n,x,d=N,X,Q(new)
    gamma=Q(3,1000)
    need(d>6+gamma*n*n and 16*x==n*n,"doubling start")
    # x=n^2/16. Compare at n=128. The first inequality compares
    # linear functions of x. n^2 exp(-.15 n) decreases for n>=128.
    need(slope/2>16*gamma and floor+slope*x/2>6+gamma*n*n,"transverse price")
    need(49+Q(3,2)*(7+4)*Q(21,10)<84,"flux coefficient")
    need(slope*n>2 and price(n,n,4*x,4*x)<Q(1,10000),"plane price")
    need(84**4*pos(Q(6,10000))<exponential(Q(18))[0],"doubling margin")
    print(json.dumps(dict(status="PASS",transient=rows,
                     tension_lower=str(gamma)),indent=2))


if __name__=="__main__":
    main()
