"""Enclose the single-ratio growth estimates with Arb."""
from pathlib import Path
import runpy
from fractions import Fraction as Q
from flint import arb, ctx
import json


def need(cond,msg):
    if not cond:
        raise ArithmeticError(msg)


def z(x):
    x=Q(x)
    return arb(x.numerator)/x.denominator


def phi(r):
    return 2*(1+r).log()-(1+r*r).log()


def inverse(a):
    p=(-a).exp()
    need(2*p>1,"outside binary range")
    return (1-p)/(p+(2*p-1).sqrt())


def cost(r):
    return (1+r)/(1-r)*((1+r*r)*(1+r).log()/r-r*r.log())


def enlarge(r,u):
    need(r>0 and r<z("0.25"),"spatial input")
    return inverse(2*u*(1+r).log()-(1+(2*u*r.log()).exp()).log())


def step(r,s):
    u=z(Q(s+1,s))
    for _ in range(3):
        r=enlarge(r,u)
        need(r>0 and r<z("0.25"),"spatial output")
    return (u*r.log()).exp()


def final_margin(r,b,s):
    if r>=b:
        return
    a=3*cost(b)
    if r*(a/s).exp()<b:
        return (-r.log()-a*(1+z(Q(1,s))))/s



def bridge(length,a,b="0.01",goal="0.000005"):
    r=inverse(z(a))
    original=r
    for s in range(length,4096):
        m=final_margin(r,z(b),s)
        if m is not None and m>0 and r<z(goal):
            return s,original,r,m
        r=step(r,s)
    raise ArithmeticError("no crossing")


def main():
    int_result=runpy.run_path(str(Path(__file__).with_name("one_box.py")))
    ctx.prec=384
    rows=[]
    for L,c in [(1,".030"),(2,".025"),(2,".040"),(2,".044"),(3,".049"),(4,".052")]:
        ref=int_result["finish"](L,c)
        s,start,r,m=bridge(L,c)
        need(s==ref["terminal"] and r<z(Q(ref["stop"],int_result["N"])),
             "integer enclosure")
        need(m>z(Q(ref["rate_lower"])),"integer contraction rate")
        rows.append(dict(time=L,threshold=c,steps=s-L,lower=m.str(16)))
    for B,b,a in [(64,".03",".055"),(256,".0305",".058")]:
        m=final_margin(inverse(z(a)),z(b),B)
        need(m*B>z(".03" if B==64 else ".01"),"uniform margin")
    L=2400
    thermal=21*Q(64,125)**2*(2*L)**3*4000*Q(30,31)**(L//2-2)
    need(thermal<Q(".022"),"prior Wilson control")
    print(json.dumps(dict(status="PASS",precision=ctx.prec,rows=rows,
                          Wilson_upper="0.022",Wilson_control_length=2400),
                     indent=2))


if __name__=="__main__":
    main()
