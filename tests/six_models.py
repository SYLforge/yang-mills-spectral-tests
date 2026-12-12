"""Independent interval inputs for the rectangular criterion."""
from fractions import Fraction as Q
from pathlib import Path
from flint import ctx, arb
import runpy
import json
import sys

here=Path(__file__).resolve().parent
test=runpy.run_path(str(here/"six_shapes.py"))
ising=runpy.run_path(str(here/"ising.py"))
need,certify=test["need"],test["certify"]


def bracket(x):
    """Outward rounding to a rational interval."""
    d=10**64
    lo=int((x*d).lower().floor().fmpz())
    hi=int((x*d).upper().ceil().fmpz())
    need(hi-lo<=3,"insufficient precision")
    return [str(Q(lo,d)),str(Q(hi,d))]


def order(L):
    a,b,e,c=[ising["partition"](i*L,j*L,3).log() for i,j in ((1,1),(1,3),(3,3),(2,2))]
    data=dict(rank=2,length=L,dimension=2,corners=[bracket(x) for x in [a,b,e]],
              center=bracket(c))
    decision=certify(data)
    score=(a+2*b+e-4*c)*decision["parameters"]["den"]
    need(all(decision["rank_checks"]),"Ising effective rank")
    need((score<1 and decision["status"]=="SUFFICIENT") or
         (score>1 and decision["status"]=="INCONCLUSIVE"),"Ising curvature")
    return data,dict(L=L,scaled=score.str(15),passes=score<1)


def wilson(k,L):
    # Conditional on the analytical bound for the pure Wilson model.
    # Use an identical uncertainty range at the corners and the center.
    err=14*(-arb("3.2")-arb(".15")*L).exp()
    lo=bracket(arb(k).log())[0]
    hi=bracket(arb(k).log()+err)[1]
    data=dict(rank=k,length=L,dimension=4,corners=[[lo,hi]]*5,center=[lo,hi])
    r=certify(data)
    return dict(rank=k,L=L,bound=err.str(15),passes=r["status"]=="SUFFICIENT")


def bad_curvature():
    # A two-dimensional layer extended to four dimensions by independent
    # copies, one per transverse pair of sites, and all six orientations.
    # Each layer carries a constant binary label.  F is multiaffine.
    L=2
    def log2(a):
        return sum(a[i]*a[j] for i in range(4) for j in range(i))
    c=[log2([L]*(4-j)+[3*L]*j) for j in range(5)]
    central=log2([2*L]*4)
    from math import comb
    need(sum(comb(4,j)*c[j] for j in range(5))==16*central,"curvature")
    intercepts=[(3*a-b)//2 for a,b in zip(c,c[1:])]
    need(len(set(intercepts))==4,"variable ranks")
    return dict(log2_corners=c,log2_center=central,log2_ranks=intercepts)


def spin(z):
    # P=4*z^2, u=1-1/(2z). At fixed distance the 2 by 2
    # chain freezes, while the second thermal probability vanishes.
    q=Q(2*z-1,2*z)
    period=(2*z)**2
    def T(t):
        b=q**t
        return [[(9+16*b)/25,12*(1-b)/25],[12*(1-b)/25,(16+9*b)/25]]
    A=T(1)
    need(A[0][0]*A[1][1]-A[0][1]**2==q,"eigenvalues")
    label=Q(9,25)
    h=T(period)
    need(h[0][0]/(h[0][0]+h[1][1])-label==(1-2*label)*q**period/(1+q**period),
         "one site")
    # A separated product of m equal indicators.
    n=3
    for m in range(1,6):
        v=T(n)[0][0]**(m-1)*T(period-(m-1)*n)[0][0]/(1+q**period)
        need(label-q**period-(m-1)*(1-q**n)<=v<=label+q**(period-(m-1)*n),
             "train")
    return dict(z=z,period=period,second_probability=float(q**period/(1+q**period)),
                first_label=float(h[0][0]/(1+q**period)))


def main():
    ctx.prec=384
    if len(sys.argv)>1:
        need(sys.argv[1:]==["--ising-input"],"expected --ising-input")
        print(json.dumps(order(30)[0],indent=2))
        return
    results=[order(L)[1] for L in range(16,43)]
    need(all(row["passes"]==(row["L"]>=30) for row in results),"crossing")
    cert=[]
    for k,L in enumerate((227,334,426),1):
        a,b=[wilson(k,n) for n in (L-1,L)]
        need(not a["passes"] and b["passes"],"conditional Wilson input")
        cert.extend((a,b))
    print(json.dumps(dict(status="PASS",bits=ctx.prec,ising=results,
                          conditional_wilson=cert,zero_curvature=bad_curvature(),
                          chain=[spin(e) for e in (3,5,8,16,24)]),indent=2))


if __name__=="__main__":
    main()
