"""Exact constants for the gauge-cut perturbation and two-seam pressure bounds."""
from fractions import Fraction as Q
from pathlib import Path
import json
import runpy


here=Path(__file__).resolve().parent
cuts=runpy.run_path(str(here/"cut_check.py"))


def need(x,name):
    if not x:
        raise ArithmeticError(name)


def atanh_lower(x,terms=6):
    # log(x), x>=1
    y=(x-1)/(x+1)
    return 2*sum(y**(2*i+1)/Q(2*i+1) for i in range(terms))


def main():
    certificate=cuts["prove"]()
    force=Q(certificate["forced_sum"])
    theta=cuts["C"]
    baseline=Q(31,250)
    eta=1/(1-baseline)
    target=Q(3,500)
    z=Q(11,10)   # z = exp(m/2).
    tail=8
    length=512
    maxlinks=32
    strength=Q(1,10000)
    def cosh_half_units(n):
        return (z**n+z**(-n))/2
    row=18*cosh_half_units(2)*strength + Q(maxlinks-1,2)*cosh_half_units(2*tail+1)*strength
    need(row<target,"weighted residual row")
    retained=eta*(1-theta)*(1-target/(1-6*theta))*force
    loss=18*baseline*eta + baseline*cuts["temporal_cost"](z)
    margin=1+retained-loss-(1+2*eta*baseline+eta*target)*target
    need(margin>Q(1,200),"coercivity")
    need(6*Q(1,2)+strength/2<4,"seam variation")
    need(length>4*tail,"seam separation")
    # For a cover k=1,2 the bound on squared seam energy is 128*k*r*area.
    # The combined mixed derivative is bounded by (256+2*128)*r*area.
    # Four directions of doubling, each with area-times-repetition 8 L^3.
    pressure=4*8*512*tail*length**3*200*z**(-(length-4*tail))
    need(pressure<Q(1,20000),"coarse partition pressure")
    need(Q(1,20000)+Q(1,600)<Q(1,512),"matching budget")
    # Small-defect doubling in dimension at most four.
    d=Q(1,512)
    step=Q(101,50)
    need(Q(1,2)/(1-Q(1,32))**4 <= Q(3,5),"quadratic loss")
    need(2+Q(3,5)*Q(1,32)<=step and d*step**3<Q(1,32),"inductive range")
    need(Q(3,5)*sum(2**(3-i)*step**(2*i) for i in range(4))<=80,"doubling constant")
    need(atanh_lower(Q(512,80),20)>Q(37,20),"rate lower bound")
    need(2*atanh_lower(Q(31,30))>Q(655,10000),"unperturbed rate")
    need(2*atanh_lower(z)>Q(19,100),"perturbed rate")
    return dict(status="PASS",residual_row=str(row),margin=str(margin),
                pressure_upper="1/20000",admissible_pressure_error="1/600",
                small_defect_threshold="1/512",propagation_factor=80,
                lattice_rate_times_base_length_lower="37/20",
                continuum_dynamics_input_established=False)


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
