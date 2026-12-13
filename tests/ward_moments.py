"""Brillouin-zone check of the regularized score coefficient.

Use exact rational exponential generating functions of the lazy walk.
The only integral not reduced to a polynomial moment is g4(0), enclosed
by the Green function code in this directory.
"""
from pathlib import Path
from math import factorial
import json
import runpy
from flint import fmpq as Q,fmpq_poly as Poly,arb,ctx


def check(b):
    if not b:
        raise ArithmeticError("lazy-walk integral")


def returns(N):
    # 16t=8+2 sum cos(p_i). E exp(z 16t)=exp(8z) I_0(2z)^4.
    fac=[factorial(i) for i in range(N+1)]
    f=Poly([Q(8**i,d) for i,d in enumerate(fac)])
    b=Poly([Q(1,fac[i//2]**2) if i%2==0 else 0 for i in range(N+1)])
    for _ in range(4):
        f=(f*b).truncate(N+1)
    v=[f[j]*fac[j]/(16**j) for j in range(N+1)]
    check(v[:3]==[1,Q(1,2),Q(9,32)] and all(0<u<=1 for u in v))
    return v


def integral(a,n):
    # I_n averaged = 3*(g4-1/8) plus the following rational correction.
    # Here n is the number of steps in the Green polynomial.
    def b(j):
        return 8*(2*a[j+2]-a[j+1])/(j+1)
    u=-sum(2*a[i+1]-a[i]+a[i+n]/2 for i in range(n))/16
    v=sum(min(j+1,2*n-1-j)*(-4*b(j)-12*b(j+n)+6*b(j+2*n))
          for j in range(2*n-1))/256
    return (u+v) if n else Q(0)


def main():
    ctx.prec=580
    g=runpy.run_path(str(Path(__file__).with_name("wilson_green.py")))["green"]
    g0=g((0,0,0,0))
    counts=[0,1,2,4,8,16,32,64,128,256]
    a=returns(4*max(counts)+2)
    out=[]
    for n in counts:
        delta=integral(a,n)
        I=3*(g0-arb(1)/8)+arb(delta)
        check(I.is_finite() and I.rad()<arb("1e-25"))
        out.append(dict(steps=n,total=I.str(20),scaled=(n*I).str(19)))
    print(json.dumps(dict(status="PASS",moments=len(a),
          bits=ctx.prec,green=g0.str(28),rows=out),indent=2))


if __name__=="__main__":
    main()
