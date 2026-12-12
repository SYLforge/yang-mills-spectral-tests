"""Exact scalar parts of the SU(3) proof, separate from the interval test."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json
import runpy


def check(b,s):
    if not b:
        raise ArithmeticError(s)


def exp_bounds(x,n):
    check(0<=x<n+2,"tail radius")
    t=p=Q(1)
    for j in range(1,n+1):
        t=t*x/j
        p+=t
    return p,p+t*x/(n+1)/(1-Q(x,n+2))


def analytic():
    b,c,r,h=Q(6,5),Q(31,250),Q(27,200),Q(1,25)
    # Four independent coordinates at width 1/2 in the normalized metric.
    check(Q(123,1000)/(1-Q(1,12))<r,"covariance")
    check(r**2/12<h*h,"center error")
    eps=h/(1-b*r)
    a=Q(13,25)
    check(b*(5+a)+Q(7,4)*b*eps<Q(27,4),"operator norm")
    check(3*b+b*eps<Q(11,3),"one-sided support inequality")
    x=r/24+b*h*eps
    check(0<x<Q(1,125) and c/(1-x)<Q(1,8),"maximal correlation")
    return dict(max_shift_error=str(eps),exponent=str(x),angle_upper=str(c/(1-x)))


def tree():
    folder=Path(__file__).resolve().parent
    m=runpy.run_path(str(folder/"cut_check.py"))
    data=json.loads((folder/"cut_templates.json").read_text("utf8"))
    check(m["prove"]()["status"]=="PASS","geometry")
    c=Q(1,8)
    R=m["R"]
    e=m["E"]
    touched=set.union(*m["faces"](e))-{e}
    load=Counter()
    total=0
    for rec in data["templates"]:
        alpha=rec["alpha"]
        u=rec["vec"]
        cut,graph=m["load_graph"](rec)
        total+=alpha
        for i,(edge,adj) in enumerate(zip(cut,graph)):
            den=8*u[i]-sum(u[j] for j in adj)
            check(den>0,"positive margin")
            wi=-(-8*R*u[i]//den)
            check(wi*den>=8*R*u[i],"round up")
            for y in m["orbit"](edge):
                load[y]+=alpha*wi

    def usage(active):
        return max(Q(v,R**2*len(m["ISOMETRIES"])) for edge,v in load.items()
                   if (edge in touched)==active)
    a,b=usage(True)*(1-c),usage(False)
    f=Q(total,R)/max(a,b)
    check(f>=Q(653,400),"force")
    k=1+Q(653,400)-18*c/(1-c)
    z=Q(33,25)
    km=k-c*m["temporal_cost"](z)
    check(1-6*c>k>Q(3,50) and km>Q(1,500),"weighted gap")
    # Optional short continuous interactions. The range in link midpoints is 8.5.
    z=Q(11,10)
    ch=lambda j:(z**j+1/z**j)/2
    d=Q(1,10**4)
    loss=d*(18*ch(2)+Q(31,2)*ch(17))
    check(loss<Q(3,500),"diameter risk")
    loss=Q(3,500)
    pert=k-c*m["temporal_cost"](z)-Q(653,400)*loss/(1-6*c)-(1+(2*c+loss)/(1-c))*loss
    check(pert>Q(7,1000),"perturbed margin")
    return dict(active=str(a),outside=str(b),total_force=str(f),zero=str(k),weighted=str(km),
                perturbation=str(pert),perturbed_lower="7/1000")


def flux():
    z=Q(33,25)
    n=230
    C=4*500*42*Q(9,10)**2
    check(C==68040,"seam budget")
    logs=[]
    for t,A in ((106,4*n**3),(110,8*n**3),(126,(8*n)**3)):
        u=C*A/z**(t-2)
        check(u<1,"D(t)")
        logs.append(float(u))
    check(64<z**16,"volume growth")
    e=exp_bounds(Q(1),12)[1]
    check(e<3 and 2*e**68<z**(2*124),"initial occupation")
    # l_j - (110+16 j) >= 124 * 4^j by induction.
    check(236-110>=124 and 4*110>=110+16,"growth transverse")
    check((230-126)>=104 and 230>16 and 2*1000<z**(2*104),"plane correction")
    check(Q(3*460,460-236)<7 and 8**2+7*(8+1)==127,"transverse cost")
    check(exp_bounds(Q(5),20)[0]>127 and 4*5+Q(6,1000)<21,"plane cost")
    check(7-5-Q(2,1000)>0 and 4*7-21==7,"induction")
    return dict(thermal_upper_display=logs,base_period=n,exp_half_rate=str(z),
                area=str(Q(61,n**2)))


if __name__=="__main__":
    print(json.dumps(dict(status="PASS",angular=analytic(),cuts=tree(),scales=flux()),indent=2))
