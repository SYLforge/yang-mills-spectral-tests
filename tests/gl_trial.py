"""Enclose two evaluations of the same planar magnetic trial.

The prefactor multiplying the lowest-level section is linear in the
response. This makes the entire integrand a trigonometric polynomial
after a controlled Fourier truncation.
"""
from flint import arb,acb,acb_mat,ctx
from pathlib import Path
from runpy import run_path
from itertools import product
import json


coef = run_path(str(Path(__file__).with_name("gl_coefficients.py")))
coefficients = coef["coefficients"]
require = coef["require"]
length = coef["length"]


def geometry(k,Q,N=8,M=52):
    require(M>6*N)
    basis = range(-N,N+1)
    U = acb_mat([[(acb(2*n*j)/M).exp_pi_i() for j in basis] for n in range(M)])
    r = {}
    for i,j in product(basis,repeat=2):
        b = length(i,j)
        x = arb(i)+arb(j)/2
        y = -j*arb(3).sqrt()/2
        w = (-1)**(k*i*j%2)*(-Q*b/4).exp()
        num = w/(Q*b) if b else arb(0)
        r[i,j] = [w,num,-Q*b*w,acb(0,x*w),acb(0,y*w),acb(0,x*num),acb(0,y*num)]

    def tail(n):
        return 24*Q*n**3*(-3*Q*n*n/16).exp()

    require(tail(N+2)<tail(N+1)/2)
    allowance = (2*tail(N+1)).upper()
    mats = [U*acb_mat([[r[i,j][l] for j in basis] for i in basis])*U.transpose()
            for l in range(7)]
    # All products inside the quadrature have degree at most 6N per
    # index. A uniform tail error is added separately to the integral.
    return [[m[i,j].real for m in mats] for i,j in product(range(M),repeat=2)],allowance


def costs(row,m,eps,sig,gamma,S,Q):
    R,psi,lap,Rx,Ry,px,py = row
    s = 1-(1-sig)*eps*m
    tau = eps*m/s
    u = psi+gamma*(R-1-S)
    p = 1-tau*u
    dx,dy = -tau*(px+gamma*Rx),-tau*(py+gamma*Ry)
    rho = m*R*p*p
    b = -m*(R-sig)
    kinetic = m*s*(p*p*(R+lap/2)+Q*(p*(dx*Rx+dy*Ry)+R*(dx*dx+dy*dy)
              -tau*p*p*(px*Rx+py*Ry)+tau*tau*p*p*R*(px*px+py*py)))
    raw = (kinetic-rho)/eps-rho+rho*rho+b*b/2
    fx,fy = dx+tau*px*p,dy+tau*py*p
    defect = m*s*Q*R*(fx*fx+fy*fy)
    completed = defect/eps-rho+rho*rho/2+(b+rho)*(b+rho)/2
    return raw,completed,rho,b


def check(k):
    Q,S,A,B,C = coefficients(k)
    gamma = B/C
    sample,err = geometry(k,Q)
    # For k <= 4 a bound of 100 for each of the seven global series
    # follows from the Gaussian shell majorant, checked below.
    n = 8
    W = sum(24*Q*j**3*(-3*Q*j*j/16).exp() for j in range(1,n+1))
    require(W+1+err < 100)
    # Evaluate a common mean-value bound for omitted modes. The function
    # is polynomial in all seven variables. Automatic interval derivatives
    # are unnecessary: expand each monomial by a uniform box estimate.
    # For |input|<=100, |gamma|<1, Q<=30, eps>=.01, .75<=s<=1,
    # |tau|<=1, m<=1, S<1, the l1 coefficient norm at radius 100
    # of either energy polynomial is <10^18. Degree<=6 gives 10^18
    # as a Lipschitz bound at this radius.
    require(gamma<1 and Q<=30 and S<1)
    u,p,d = 100,203,200
    r,b = u*p*p,u+1
    kin = p*p*(u+u)+30*(p*2*u*d+u*2*d*d+p*p*2*u*u+p*p*u*2*u*u)
    dev = 30*u*2*(d+u*p)**2
    require(100*(kin+r)+r+r*r+b*b < 10**18)
    require(100*dev+r+r*r+(r+b)**2 < 10**18)
    extra = arb(0,(arb(10)**18*err).upper())
    rows = []
    for sig in [0,1]:
        m = 1/(1+sig+S)
        delta = m*S/(2*(1+sig))
        gain = m**3*(2*A+B*B/C)
        for den in [10,25,100]:
            eps = arb(1)/den
            out = [arb(0)]*4
            for v in sample:
                out = [x+y for x,y in zip(out,costs(v,m,eps,sig,gamma,S,Q))]
            x,y,rho,b = [t/len(sample)+extra for t in out]
            require(all(t.is_finite() and t.rad()<arb('1.e-14') for t in (x,y,rho,b)))
            require(x.overlaps(y))
            require(b.overlaps(-m*(1-sig)))
            d = y+arb(1)/(2*(1+sig))
            require(0<d and d<delta)
            rows.append([k,sig,den,d.str(15),((delta-d)/(eps*gain)).str(13),
                         rho.str(15),b.str(15)])
    return rows


def main():
    ctx.prec=220
    rows = sum((check(k) for k in [1,2,3,4]),[])
    print(json.dumps({"status":"PASS","g":2,"lambda":1,
                      "columns":["k","sigma","inverse_epsilon","trial_defect",
                                 "gain_over_linear","mean_density","shift_over_epsilon"],
                      "rows":rows},indent=2))


if __name__=="__main__":
    main()
