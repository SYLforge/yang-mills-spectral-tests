"""Interval constants for a uniform low-angle bound. Uses python-flint."""
from flint import arb,ctx
import json


def need(ok):
    if not ok:
        raise ArithmeticError("angular enclosure")


def bisect(f,a,b,n):
    need(f(a)<0 and f(b)>0)
    for _ in range(n):
        m = (a+b)/2
        v = f(m)
        if v>0:
            b=m
        elif v<0:
            a=m
        else:
            raise ArithmeticError("ambiguous sign in bisection")
    return a.union(b)


def main():
    ctx.prec=384
    pi=arb.pi()
    t = bisect(lambda x:x*x.cos()-x.sin(),pi,3*pi/2,232)
    rho=-t.cos()
    a = bisect(lambda x:rho*x-x.sin(),arb(2),pi,160)
    need((t*t.cos()-t.sin()).contains(0))
    need((rho*a-a.sin()).contains(0))
    need(1/(2*pi)<rho<arb(".218"))
    need(arb(".00222")<rho**4<arb(".00223"))
    need(arb("2.55")<a<arb("2.56"))
    values = {"critical_point":t,"sidelobe":rho,"one_pass_variance":rho**2,
              "two_pass_variance":rho**4,"first_crossing":a,
              "cost_ratio":a/pi,"minimax_lower":1/a.cosh()}
    need(all(v.is_finite() and v.rad()<arb("1e-43") for v in values.values()))
    print(json.dumps(dict(status="PASS",bits=ctx.prec,
            intervals={k:v.str(30) for k,v in values.items()}),indent=2))


if __name__=="__main__":
    main()
