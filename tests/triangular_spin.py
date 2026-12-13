"""Ball arithmetic for unit length trials on a two-flux triangular cell.

Only the scalar density and the Gram matrix of three raised sections are
needed. The weighted sum of absolute Fourier coefficients controls aliasing.
"""
from math import comb,factorial
from itertools import product
from flint import arb,acb,acb_mat,ctx
import json


def require(cond):
    if not cond:
        raise ArithmeticError("theta trial enclosure")


def plus(*items):
    out = {}
    for p in items:
        for k,c in p.items():
            out[k] = out.get(k,0)+c
    return out


def scale(a,p):
    return {k:a*c for k,c in p.items()}


def times(p,q):
    out = {}
    for (a,b),c in p.items():
        for (i,j),z in q.items():
            k = (a+i,b+j)
            out[k] = out.get(k,0)+c*z
    return out


def star(p):
    return {(-i,-j):acb(c).conjugate() for (i,j),c in p.items()}


def symbol(k):
    i,j = k
    return acb(-j*arb(3).sqrt()/2,i+arb(j)/2)


def deriv(p):
    return {k:symbol(k)*c for k,c in p.items()}


def power(z,n):
    return z**n if n else acb(1)


def gram(i,j,r,Q):
    def factor(z):
        return sum((2/Q)**l*factorial(l)*comb(i,l)*comb(j,l)*
                   power(-z,i-l)*power(z.conjugate(),j-l)
                   for l in range(min(i,j)+1))
    return {k:v*factor(symbol(k)) for k,v in r.items()}


def inner(p,q,G):
    return plus(*(times(G[i,j],times(star(x),y))
                  for i,x in enumerate(p) for j,y in enumerate(q)))


def norm(p):
    return sum(abs(c)*(arb(3)/2)**max(abs(i),abs(j)) for (i,j),c in p.items())


def sample(poly,N):
    n = max(max(abs(i),abs(j)) for i,j in poly)
    kk = range(-n,n+1)
    U = acb_mat([[(acb(2*t*k)/N).exp_pi_i() for k in kk] for t in range(N)])
    B = acb_mat([[poly.get((i,j),0) for j in kk] for i in kk])
    return U*B*U.transpose()


def trial(a,b,Q,N=80):
    # a and b are integers in thousandths. Use one scalar mode for each
    # vector in the six-direction first shell.
    r = {(i,j):acb((-Q*(i*i+i*j+j*j)/4).exp())
         for i,j in product(range(-4,5),repeat=2)}
    g = {(i,j):v for (i,j),v in r.items() if i*i+i*j+j*j==1}
    G = {(i,j):gram(i,j,r,Q) for i in range(3) for j in range(3)}
    one = {(0,0):acb(1)}
    v = [one,scale(arb(a)/1000,deriv(g)),scale(arb(b)/1000,deriv(deriv(g)))]
    w = [plus(deriv(p),scale(2*(j+1)/Q,v[j+1] if j<2 else {}))
         for j,p in enumerate(v)]
    m,z,t = inner(v,v,G),inner(v,w,G),inner(w,w,G)
    dm = deriv(m)
    # Check a bound for the omitted part of all four series. In shell n
    # there are 8n frequencies, |symbol| <= 2n and |symbol|² >= 3n²/4.
    # For i,j<=2 the Gram polynomial is bounded by 4*(2n)^4. At most
    # two further shifts (total symbol <= 2) enter each product.
    require(sum(map(norm,v)) < 2 and sum(map(norm,w)) < 2)
    def tail(n):
        return 8*n*(arb(3)/2)**n*4*(2*n)**4*(2*n+2)*4*(-3*Q*n*n/16).exp()
    # Tail ratio decreases by comparison of successive positive factors.
    require(tail(6)/tail(5)<arb("0.01") and 2*tail(5)<arb("1e-15"))
    eps = arb("1e-15")
    x = norm(plus(m,scale(-1,one)))+eps
    d = norm(dm)+eps
    require(x<arb(".7"))
    B = Q*((norm(t)+eps)/(1-x)+(d*d/4+d*(norm(z)+eps))/(1-x)**2)
    alias = B*(arb(2)/3)**N
    require(alias < arb("1e-11"))
    M,Z,T,D = [sample(p,N) for p in [m,z,t,dm]]
    err = arb(0,eps.upper())
    e = arb(0)
    for i,j in product(range(N),repeat=2):
        s = M[i,j].real+err
        q = T[i,j].real+err
        f = D[i,j]+acb(err,err)
        r = Z[i,j]+acb(err,err)
        require(s>0)
        e += q/s+((f.real*f.real+f.imag*f.imag)/4-r.real*f.real-r.imag*f.imag)/s**2
    e = Q*e/(N*N)+arb(0,alias.upper())
    require(e.rad() < arb("1e-10"))
    return {"coefficients":[a,b],"points":N*N,"oscillation_norm":x.str(10),
            "alias_allowance":alias.str(10),"excess":e.str(18)},e


def main():
    ctx.prec = 145
    Q = 8*arb.pi()/arb(3).sqrt()
    bare,x = trial(0,0,Q)
    improved,y = trial(363,-118,Q)
    require(y<x and y<arb(".013641"))
    print(json.dumps({"status":"PASS","rank":2,"period_square":Q.str(22),
                      "normalized":bare,"corrected":improved},indent=2))


if __name__=="__main__":
    main()
