"""A proof by integer inequalities for the small initial lengths.

The powers of integers, comparisons and Taylor bounds determine validity.
Floats propose the first guesses for rounding fractional powers only.
"""
from fractions import Fraction as Q
from math import isqrt
import json


def need(c,label):
    if not c:
        raise ArithmeticError(label)


N=10**15


def upper_exp(x,n=16):
    need(0<x<n+2,"Taylor ratio")
    total=t=Q(1)
    for i in range(1,n+1):
        t*=x/i
        total+=t
    return total+t*x/(n+1)/(1-x/(n+2))


def inverse(num,den):
    """Upper bound on small r*N from (1+r)^2/(1+r^2) = num/den."""
    need(den<num<2*den,"nonbinary target")
    x=num-den
    # Solve x r^2 - 2 den r + x =0. Floor of the square root gives
    # an upper bound for its smaller root after scaling by N.
    v=(N*den-isqrt((den**2-x**2)*N*N)+x-1)//x
    need(0<v<N//4 and (N+v)**2*den>=(N*N+v*v)*num,"inverse cost")
    return v


def power(x,s,upper):
    """Round N*(x/N)^((s+1)/s) in the required direction."""
    v=int(N*(x/N)**(1+1/s))
    y=x**(s+1)
    if upper:
        while N*v**s<y:
            v+=1
        need(v>0 and N*v**s>=y,"power upper bound")
    else:
        while N*v**s>y:
            v-=1
        need(v>=0 and N*v**s<=y,"power lower bound")
    return v


def step(x,s):
    for _ in range(3):
        need(0<x<N//4,"spatial input")
        top=power(N+x,s,True)
        low=power(x,s,False)
        x=inverse(top**2,N*N+low**2)
    y=power(x,s,True)
    need(0<y<N//4,"time output")
    return y


def finish(L,cost,smax=1500):
    ceiling=upper_exp(Q(cost))
    x=inverse(ceiling.numerator,ceiling.denominator)
    x0=x
    for s in range(L,smax+1):
        if x<=N//200000 and s>=8:
            rate=(9-Q(16,5*s))/s
            return dict(length=L,cost=cost,start=x0,terminal=s,stop=x,
                        rate_lower=str(rate),display=float(rate))
        x=step(x,s)
    raise ArithmeticError("no terminal bound")


def calculus():
    # Decimal entries in the analytic large-length proof.
    rows=[("0.055",64,"0.0283","0.030","1.160","0.03"),
          ("0.058",256,"0.0299","0.0305","1.162","0.01"),
          ("0.01",8,"0.000005","0.01","1.0666","0")]
    report=[]
    for a,s,r,b,c,v in rows:
        a,r,b,c,v=map(Q,(a,r,b,c,v))
        if v>0:
            need(upper_exp(a)<(1+r)**2/(1+r*r),"initial odds")
            need(upper_exp(3*c*(1+Q(1,s))+v,40)*r<1,"analytic rate")
        else:
            need(upper_exp(Q("12.2"),80)*r<1 and 3*c<Q("3.2"),"terminal rate")
        need(r*upper_exp(3*c/s,30)<b,"spatial costs stay small")
        # -log b = log(1/b) bounded from above by the atanh series.
        x=(1-b)/(1+b)
        J=480
        lb=2*sum(x**(2*i+1)/(2*i+1) for i in range(J))
        ub=lb+2*x**(2*J+1)/((2*J+1)*(1-x*x))
        cost=(1+b)/(1-b)*((1+b*b)*(b-b*b/2+b**3/3)/b+b*ub)
        need(cost<c,"logarithmic slope cost")
        report.append(dict(length=s,b=str(b),C=str(c)))
    return report


def main():
    out=[finish(L,cost) for L,cost in ((1,".030"),(2,".025"),(2,".040"),
                                      (2,".044"),(3,".049"),(4,".052"))]
    print(json.dumps(dict(status="PASS",denominator=N,rows=out,
                          calculus=calculus()),indent=2))


if __name__=="__main__":
    main()
