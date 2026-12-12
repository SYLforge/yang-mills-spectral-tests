"""Exact checks for the two area recursions and the Hermite estimate."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, factorial
from pathlib import Path
import runpy
import json

ext=runpy.run_path(str(Path(__file__).with_name("exterior.py")))
need=ext["need"]


def ceiling(a,b):
    return (a+b-1)//b


def bits(x):
    return (x-1).bit_length()


def sizes(k):
    p=k+1
    r=ext["colors"](k)
    w=ceiling(448*(r-1),k)+6*(r-1)
    a=2*p*bits(p)+bits(1+2*factorial(k))+2*w
    t=max(1024,ceiling(2*(3*a+bits(factorial(k))),k))
    need(k*t>=2*(3*a+bits(factorial(k))),"heat bound")
    need(p**(2*p)*(1+2*factorial(k))<=2**(a-2*w),"integer cost")
    need(k*w>=(448+6*k)*(r-1),"span")
    return dict(k=k,R=r,W=w,A=a,T_over_L_floor=t)


def rank_many():
    side=224
    xi=Q(1,4096)
    need(9*Q(17,18)**(side-1)<=xi,"cubic cutoff")
    need(1+2*xi<2 and (1+2*xi)**2*xi+2*xi*3*(2+2*xi)<16*xi,
         "short interval")
    need(side*1024*xi>=2*15,"stride")
    # First square, increasing both lengths by 32.
    need((16*xi)**1024*9**(1024+32)<Q(1,2**3072),"seed")
    need(side*1024//2>=1024+2048,"transverse tail")
    for k in range(1,9):
        r=2*k-1
        W=8*r*4096
        C=sum(comb(W,l)*2**l for l in range(r+1))
        need(C<=(1+2*W)**r<=2**300,"interpolation")
        need(9*C+1+C<=2**304,"error amplification")
    need(8*304+24<=3*1024,"iteration")
    need(2*304+8<=1024,"cube margin")
    need(Q(2048,32**2)==2,"area")
    return [sizes(k) for k in range(1,9)]


def rank_one():
    # Lower partial sums for the exponential at positive arguments.
    def ex(x):
        return sum(Q(x**j,factorial(j)) for j in range(41))
    a,b=Q(21,10),Q(1,ex(14))
    need(2*(1+b)**3<a,"large sides")
    need(4*b<1 and 16*a*b<Q(3,100000),"plane cost")
    need(49+3*11*a<119 and 119<ex(5),"growth")
    need(4*5+6*Q(3,100000)<21,"doubling margin")
    need(Q(7,1400**2)==Q(1,280000),"one-box constant")


def monic_square(nodes):
    poly=[Q(1)]
    for x in nodes:
        for _ in range(2):
            poly=[u-x*v for u,v in zip([0]+poly,poly+[0])]
    return poly


def evaluate(a,x):
    y=0
    for c in reversed(a):
        y=y*x+c
    return y


def hermite():
    # Exact polynomial division including repeated and endpoint nodes.
    trials=points=0
    for k in (1,2,3,4):
        for nodes in combinations_with_replacement([Q(0),Q(1,3),Q(99,100),Q(1)],k):
            denom=monic_square(nodes)
            for j in (2*k-1,2*k,2*k+3,6*k+1):
                a=[Q(0)]*j+[Q(1)]
                while len(a)>=len(denom):
                    c=a[-1]
                    need(c>=0,"nonnegative quotient")
                    for i in range(1,len(denom)+1):
                        a[-i]-=c*denom[-i]
                    need(a[-1]==0,"division")
                    a.pop()
                need(all(evaluate(a,x)==x**j for x in nodes),"values")
                deriv=[i*c for i,c in enumerate(a) if i]
                need(all(evaluate(deriv,x)==j*x**(j-1) for x in nodes),"derivatives")
                need(sum(map(abs,a))<=sum(2**i*comb(j,i) for i in range(2*k)),
                     "coefficient cost")
                for v in range(23):
                    x=Q(v,22)
                    need(evaluate(a,x)<=x**j,"one-sided estimate")
                    points+=1
                trials+=1
    return dict(exponents=trials,test_points=points)


def main():
    rank_one()
    print(json.dumps(dict(status="PASS",heat=rank_many(),polynomials=hermite(),
                          rank_one_denominator=280000),indent=2))


if __name__=="__main__":
    main()
