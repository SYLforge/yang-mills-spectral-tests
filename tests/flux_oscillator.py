"""Check the magnetic response in two bases over the rationals.

The examples use Fraction throughout, including extreme scale ratios.
"""
from fractions import Fraction as F
from math import factorial
import json


def require(ok):
    if not ok:
        raise ArithmeticError("magnetic response identity")


def add(p,q):
    return [x+y for x,y in zip(p+[F(0)]*max(0,len(q)-len(p)),
                                q+[F(0)]*max(0,len(p)-len(q)))]


def mul(a,p):
    return [a*x for x in p]


def norm2(p,s):
    return sum(x*x*(2*s)**j*factorial(j) for j,x in enumerate(p))


def displaced(s,l,Q,M):
    # On exp(i xi.x) R^j f let the lowering symbol be the real number l.
    # R and L acquire the conjugate pair l,l under this displacement.
    def lower(v):
        return add(mul(l,v),[2*s*j*x for j,x in enumerate(v) if j])

    def raise_(v):
        return add(mul(l,v),[F(0)]+v)

    def step(v):
        return add(v,mul(-1/Q,raise_(lower(v))))

    def coeff_step(v):
        # Polynomial coefficients in the unscaled falling-factorial basis.
        return add([(1-2*j*s/Q)*x for j,x in enumerate(v)],
                   [F(0)]+mul(-1/Q,v))

    v,w = [F(1)],[F(1)]
    V,W = [F(0)],[F(0)]
    for _ in range(M):
        V,W = add(V,mul(1/Q,v)),add(W,mul(1/Q,w))
        v,w = step(v),coeff_step(w)

    q = l*l
    def expectation(p):
        return sum(x*q**i for i,x in enumerate(p))

    p0 = expectation(W)
    d1 = sum(i*x*q**(i-1) for i,x in enumerate(W) if i)
    d2 = sum(i*(i-1)*x*q**(i-2) for i,x in enumerate(W) if i>=2)
    # Direct first-order inverse used in the crossover estimate.
    # On a positive real wave, C has symbol 1/l.
    d = [(-1)**j/l**(j+1) for j in range(M+1)]
    rv = raise_(d)
    require(rv[0]==1 and all(w==0 for w in rv[1:-1]) and rv[-1]==d[-1])
    require(2*s*d[1]==-2*s/q)
    e = sum((2*s/q)**j*factorial(j) for j in range(M+1))/q
    require(norm2(d,s)==e)
    u = [F(0)]*(M+1)
    for j in reversed(range(M+1)):
        u[j] = ((-1)**j-(2*(j+1)*s*u[j+1] if j<M else 0))/q
    require(u[0]==e)
    require(lower([t/l**j for j,t in enumerate(u)])==d)
    require(V[0]==p0)
    require(lower(V)[1]==q*(d1+2*s*d2))
    require(raise_(lower(V))==add([F(1)],mul(-1,v)))
    for _ in range(M):
        w = coeff_step(w)
    require(norm2(v,s)==expectation(w))
    b = W
    for _ in range(M):
        b = coeff_step(b)
    require(norm2(lower(V),s)==expectation(add(W,mul(-1,b))))
    return p0


def fractions(c,Q,P,t,e):
    x = t/Q
    H = 2/c*(1+2*e*x)**2+4*t*P+8*e*x*x
    r = 2/c*(1+2*e*x)/H
    w = -4*e*x/H
    a = 4*t*P/H
    b = 2*x*(e*r-w)
    require(r+a+b==1 and 0<=b<1 and 0<r<1 and w<=0)
    # The three contributions to the cost per unit mode.
    v = c*r*r/2
    l = a*a/(4*t*P)
    j = w*w/(2*e) if e else F(0)
    require((l+v+j)*H==1 and l*H==a)
    require(r*r*H<=2/c and a*a*H<=4*t*P and w*w*H<=2*e)
    require(b*b*H<=8*x*x*(2*e*e/c+2*e))
    # Tangential perturbation of the constraint. The cost increment
    # must equal the sum of squares of the three perturbations.
    for dr,dw in [(F(1,3),F(0)),(F(-1,7),e/(2+e))]:
        da = -(1+2*e*x)*dr+2*x*dw
        cost = (c*(r+dr)**2/2+(a+da)**2/(4*t*P)
                +((w+dw)**2/(2*e) if e else 0))
        excess = c*dr**2/2+da**2/(4*t*P)+(dw**2/(2*e) if e else 0)
        require(cost-1/H==excess)
    return H


def main():
    n = m = 0
    for s in [F(1,2),F(1),F(7,5)]:
        for l in [F(2),F(9,2),F(13),F(41)]:
            for Q in [l*l, l*l*F(8,7)]:
                for M in [2,3,5,8,12,19]:
                    displaced(s,l,Q,M)
                    n += 1
    for c in [F(1,10),F(1),F(9)]:
        for Q in [F(25),F(174),F(4001)]:
            for t in [F(2)**i for i in (-320,-40,-3,0,4,8,17,100,320)]+[Q]:
                for e in (F(0),F(1,2**400),F(1,2**63),F(1,5),F(1)):
                    for P in [1/Q,1/(Q-2),2/Q]:
                        fractions(c,Q,P,t,e)
                        m += 1
    print(json.dumps({"status":"PASS","displaced_polynomials":n,"regimes":m,
                      "cost_perturbations":2*m},indent=2))


if __name__=="__main__":
    main()
