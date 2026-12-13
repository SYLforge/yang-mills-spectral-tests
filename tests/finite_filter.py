"""Exact finite-range Chebyshev filters. Run with python-flint."""
from flint import fmpq_poly as Poly, fmpq as Q
import json


def check(b):
    if not b:
        raise ArithmeticError("dyadic filter identity")


def exact(p,q):
    g,r=divmod(p,q)
    check(r==Poly())
    return g


def main():
    x=Poly([0,1])
    one=Poly([1])
    T,U=one,x
    z,v=Poly(),one
    green=Poly()
    rows=[]
    for n in range(1,65):
        if (n & (n-1))==0:
            # U=T_n and v=U_{n-1} of the two Chebyshev families.
            mask=(v/n)**16
            check(U*U+(1-x*x)*v*v==one)
            check((one-mask*mask)==16*(one-x)*green)
            check(green(1)==Q(2*(n*n-1),3))
            check(mask.degree()==16*(n-1))
            check(green.degree()==(32*(n-1)-1 if n>1 else -1))
            base=sum((U**(2*k) for k in range(16)),Poly())
            inc=(1+x)*mask**2*v**2*base/16
            rest=exact(inc,mask)
            check(inc*16*(one-x)==mask**2*(1-U**32))
            check(inc(1)==2*n*n)
            check(rest.degree()<64*n)
            rows.append(dict(scale=n,mask_degree=mask.degree(),
                             green_degree=green.degree(),increment_degree=inc.degree(),
                             factored_degree=rest.degree(),zero_momentum=str(green(1))))
            green+=inc
        T,U=U,2*x*U-T
        z,v=v,2*x*v-z
    print(json.dumps(dict(status="PASS",rows=rows),indent=2))


if __name__=="__main__":
    main()
