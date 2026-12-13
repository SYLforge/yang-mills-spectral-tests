"""Enclosures for the SU(2) orientation estimator from two adjacent layers."""
from pathlib import Path
from flint import arb,ctx
import runpy
import json


def need(ok):
    if not ok:
        raise ArithmeticError("adjoint limit")


def exact():
    ctx.prec = 580
    green = runpy.run_path(str(Path(__file__).with_name("wilson_green.py")))["green"]
    def g(*s):
        return green((0,)*(4-len(s))+tuple(sorted(s)))
    c = 4*(g(1)-g(1,1))
    var = 2*(42*g(1)-72*g(1,1)+6*g(1,2)+24*g(1,1,1))/9
    # Compare with the polynomial identities in the time variable using
    # the discrete Green equation, including the delta at time zero.
    u = g()-2*g(1)+g(2)
    v = 1+g(3)-4*g(2)+7*g(1)-4*g()
    need((c-2*u/3).contains(0) and (var-2*v/9).contains(0))
    need(0<c<arb(1)/10 and 0<var<arb(1)/4)
    component = var/(2*c*c)
    avg = 2*(component*2/arb.pi()).sqrt()
    rms = (3*component).sqrt()
    m = 8*(2*g()-arb(1)/4)
    values = {"cross":c, "antisymmetric":var, "component_variance":component,
              "mean_scaled_angle":avg,"rms_scaled_angle":rms,
              "su2_layer_coefficient":m}
    need(all(a.is_finite() and a>0 and a.rad()<arb("1e-32")
             for a in values.values()))
    return values


if __name__=="__main__":
    print(json.dumps(dict(status="PASS",bits=580,
                          values={k:v.str(30) for k,v in exact().items()}),indent=2))
