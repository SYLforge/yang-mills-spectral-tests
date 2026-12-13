"""Enclose the curvature variance of the normalized triangular map.

Coordinates run over the two density phases. The weighted Fourier norm
controls the mean of nonconstant mesh aliases, including the reciprocals.
"""
from flint import arb,acb,acb_mat,ctx
from itertools import product
import json


def need(ok):
    if not ok:
        raise ArithmeticError("curvature trial enclosure")


def trial(k,M=128,N=6):
    Q = 4*arb.pi()*k/arb(3).sqrt()
    t = arb(3)/2
    one = arb(1)
    def tail(n):
        return 24*n**3*t**n*(-3*Q*n*n/16).exp()
    need(tail(N+2)<tail(N+1)/2)
    outside = 2*tail(N+1)
    bound = arb(0,outside.upper())
    idx = range(-N,N+1)
    c = {(0,0):[acb(0)]*4}
    for i,j in product(idx,repeat=2):
        if i or j:
            b = i*i+i*j+j*j
            z = (-1)**(k*i*j%2)*(-Q*b/4).exp()
            c[i,j] = [acb(z),acb(0,(i+arb(j)/2)*z),
                      acb(0,-arb(3).sqrt()*j*z/2),acb(-b*z)]
    x,d,e,y = [sum(t**max(abs(i),abs(j))*abs(r[m]) for (i,j),r in c.items())+outside
               for m in range(4)]
    need(x<arb(".25"))
    cap = Q/2*(y/(1-x)+(d*d+e*e)/(1-x)**2)
    alias = cap*cap*t**(-M)
    U = acb_mat([[(acb(2*i*j)/M).exp_pi_i() for j in idx] for i in range(M)])
    r,a,b,l = [U*acb_mat([[c[i,j][m] for j in idx] for i in idx])*U.transpose()
               for m in range(4)]
    v = arb(0)
    for i,j in product(range(M),repeat=2):
        f = one+(r[i,j].real+bound)
        u,p,q = [z[i,j].real+bound for z in (l,a,b)]
        need(f>0)
        val = Q/2*(u/f-(p*p+q*q)/(f*f))
        v += val*val
    v = v/(M*M)+arb(0,alias.upper())
    scale = Q*Q/4*(6*(-Q/2).exp())
    need(v>0 and v.rad()<v*arb("1.e-18"))
    if k==2:
        need(arb(".214586020080264")<v<arb(".214586020080265"))
    return [k,v.str(17),(v/scale).str(17),alias.str(8)]


def main():
    ctx.prec=200
    rows = [trial(k) for k in [2,3,4,5,6,8,12,16]]
    print(json.dumps({"status":"PASS","mesh":128,"radius":6,
                      "columns":["k","variance","ratio_to_leading","alias_cap"],
                      "rows":rows},indent=2))


if __name__=="__main__":
    main()
