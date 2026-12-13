"""Enclose the two explicit comparison functions in the large-rank formula.

Their values at finite k are not error bars or direct estimates of the
unknown unit-length ground state. The first is the exact triangular sum.
"""
from flint import arb,ctx
import json


def require(ok):
    if not ok:
        raise ArithmeticError("response enclosure")


def lattice(k,Q):
    # Number of points with max(|i|,|j|)=n is 8n, with q>=3n^2/4.
    val = arb(0)
    N = 8
    for i in range(-N,N+1):
        for j in range(-N,N+1):
            if i or j:
                val += (-Q*(i*i+i*j+j*j)/2).exp()
    first = 8*(N+1)*(-3*Q*(N+1)**2/8).exp()
    require(2*(-3*Q*(2*N+3)/8).exp()<arb(1)/2 and k>=1)
    return val+arb(0,2*first.upper())


def response(Q):
    x = Q/2
    p = (-x).exp()
    v = arb(0)
    for i in range(1,4097):
        p = p*x/i
        v += p/(2*i)
        if 2*x<i and p<arb("1e-75"):
            # Later masses sum to less than the mass just retained.
            return v+arb(0,p.upper()),i
    raise ArithmeticError("increase series cutoff")


def main():
    ctx.prec = 320
    rows = []
    for k in [1,2,3,4,6,8,12,16,32,64]:
        Q = 4*arb.pi()*k/arb(3).sqrt()
        z = lattice(k,Q)
        f,n = response(Q)
        x = 3*(-Q/2).exp()/(2*f)
        leading = 3*Q*(-Q/2).exp()/2
        require(f>0 and z>0 and f.rad()<arb("1e-64") and x.rad()<x*arb("1e-50"))
        rows.append([k,z.str(16),x.str(16),(x/leading).str(13),n])
    print(json.dumps({"status":"PASS","columns":["k","theta_excess","response_term",
                      "response_over_leading","Poisson_terms"],"rows":rows},indent=2))


if __name__=="__main__":
    main()
