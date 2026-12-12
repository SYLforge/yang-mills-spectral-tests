"""Certified SU(2) two-dimensional control for the opposite-slice information.

Single spatial circle with four links, period two. No pressure measurement
or inference on the isotropic four-dimensional model is made here.
"""
from math import factorial
from flint import arb, arb_mat, ctx
import json

K=10
J=34
ORDER=(K-1)*(J+1)+1


def need(cond,msg):
    if not cond:
        raise ArithmeticError(msg)


def modes(beta):
    b=arb(beta)
    r=[b.bessel_i(j+1)/b.bessel_i(1) for j in range(K)]
    coeff=[v**4 for v in r]
    z=sum(a*a for a in coeff)
    top=(K+1)**2*((b/2)**K/factorial(K+1))**4
    q=(arb(K+2)/(K+1))**2*((b/2)/(K+2))**4
    need(0<q<1,"geometric tail")
    tail=top/(1-q)
    need(tail<arb("1e-20"),"character tail")
    need(sum((j+1)**2*coeff[j] for j in range(1,K))+tail<arb("0.45"),"kernel range")
    need(z>1 and z+tail<arb("1.02"),"trace range")
    need(arb("0.55")**2/arb("1.02")>arb("0.25"),"lower bound")
    full_z=z+arb(0,tail.upper())
    full_w=sum(a**4 for a in coeff)+arb(0,tail.upper())
    loss=2*full_z.log()-full_w.log()
    deg=2*K-1
    table=[[arb(0) for _ in range(deg)] for _ in range(deg)]
    for i,a in enumerate(coeff):
        for j,b in enumerate(coeff):
            for k in range(abs(i-j),i+j+1,2):
                for l in range(abs(i-j),i+j+1,2):
                    table[k][l]+=a*b/z
    need(table[0][0].contains(1),"normalization")
    return table,tail,loss


def quadrature():
    weights=[]
    rows=[]
    for k in range(1,ORDER+1):
        a=arb(k)/(ORDER+1)
        s=a.sin_pi()
        weights.append(2*s*s/(ORDER+1))
        rows.append([(a*m).sin_pi()/s for m in range(1,2*K)])
    return weights,arb_mat(rows)


def information(table,tail,time,weights,rows):
    h=arb(time)
    G=arb_mat([[(-4*h*j*(j+2)).exp()*v for v in row] for j,row in enumerate(table)])
    val=rows*G*rows.transpose()
    fx=rows*G
    fy=rows*G.transpose()
    def ent(x):
        need(arb(".25")<x<arb("2.25"),"range")
        return x*x.log()
    ans=arb(0)
    for i,a in enumerate(weights):
        ans+=a*(sum(b*ent(val[i,j]) for j,b in enumerate(weights))-ent(fx[i,0])-ent(fy[i,0]))
    # Chebyshev approximation to log on [1/4,9/4] through T_J, used
    # only to bound the error of quadrature of the exact logarithm.
    need(2*(K-1)*(J+1)<=2*ORDER-1,"degree")
    error=6*arb("2.25")*arb(2)**(1-J)/(J+1)+36*tail
    return ans+arb(0,error.upper())


def main():
    ctx.prec=172
    w,v=quadrature()
    rows=[]
    for b in ("2.5","3"):
        f,tail,l=modes(b)
        x=information(f,tail,"0",w,v)
        y=information(f,tail,".1",w,v)
        need(0<y<x and 0<l<2*x and 2*x<arb(".044"),"information comparisons")
        need(x.rad()<arb("1e-10") and y.rad()<arb("1e-10"),"wide ball")
        rows.append(dict(beta=b,loss=l.str(17),information=x.str(13),
                         after_heat=y.str(13),integral_first_tenth=(x-y).str(13)))
    print(json.dumps(dict(status="PASS",modes=K,degree=J,order=ORDER,
                          precision=ctx.prec,controls=rows),indent=2))


if __name__=="__main__":
    main()
