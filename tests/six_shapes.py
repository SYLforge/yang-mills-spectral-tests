"""Exact constants for a rectangular test using d+2 isotropic shapes."""
from math import comb, factorial
from fractions import Fraction as Q
from pathlib import Path
from itertools import product, combinations_with_replacement
import json, runpy

ext=runpy.run_path(str(Path(__file__).with_name("exterior.py")))
H=ext["colors"]
need=ext["need"]


def budget(k,d,r,m,b,h):
    # Base length m in units of the measured length, spacing h.
    a=ext["constants"](k,d,b,Q(h,m))
    cost=2*a["D"]**2
    extra=(r-1)*k*m
    if (1<<extra)<cost:
        return
    J=b*m
    epsilon=Q(1,256*k*2**(r*k)*(4*J*J)**(d-1))
    return dict(k=k,d=d,r=r,m=m,b=b,h=h,J=J,W=a["W"],R=a["R"],
                slack_bits=extra-(cost-1).bit_length(),den=epsilon.denominator)


def search(k,d):
    # The initial stride may be shorter than the amplified length.
    R=H(k)
    best=None
    for b in range(k+1,3*k+1):
        # Try m at the breakpoints where h rises.
        # The cost between two breakpoints can also have a feasible
        # interior, so this is only a search, not an optimality claim.
        for h in range(1,201):
            m=((R-1)*h+b-k-1)//(b-k)
            u=ext["constants"](k,d,b,Q(h,m))
            r=1+((2*u["D"]**2-1).bit_length()+k*m-1)//(k*m)
            J=b*m
            score=2**(r*k)*J**(2*d-2)
            if best is None or score<best[0]:
                best=score,(k,d,r,m,b,h)
    return budget(*best[1])


def simple(k,d,r=2):
    R=H(k)
    u=ext["constants"](k,d,2*k,Q(k,R-1))
    bits=(2*u["D"]**2-1).bit_length()
    q=(R-1)*(r-1)*k
    m=(R-1)*((bits+q-1)//q)
    return budget(k,d,r,m,2*k,k*m//(R-1))


def independent(k,d,r,m,b,h):
    """Recompute R by partitions with multiplicities and C by recurrence."""
    def count(p,j):
        if p==0:
            return 1
        if j>p:
            return 0
        return sum(comb(k+a-1,a)*count(p-j*a,j+1) for a in range(p//j+1))
    R=count(k+1,1)
    need((R-1)*h<=(b-k)*m and b>=k+1 and h>0,"stride")
    W=max(((4*k*b-k)*m+h-1)//h,6*(R-1))
    C=term=1
    for i in range(1,R):
        term=term*2*(W-i+1)//i
        C+=term
    mult=(k+1)**(2*k+2)*(C+factorial(k)*(C+1))
    need(2*mult**(2*d-2)<=2**((r-1)*k*m),"propagation")
    return k*2**(8+r*k)*(2*b*m)**(2*d-2)


def log_small(x,depth):
    need(Q(1)<=x<=Q(2),"range reduction")
    t=(x-1)/(x+1)
    lower=2*sum(t**(2*l+1)/(2*l+1) for l in range(depth))
    upper=lower+2*t**(2*depth+1)/((2*depth+1)*(1-t*t))
    return lower,upper


def log_enclosure(x,depth=60):
    if x<1:
        a,b=log_enclosure(1/x,depth)
        return -b,-a
    k=0
    while x>2:
        x/=2
        k+=1
    a,b=log_small(x,depth)
    c,d=log_small(Q(2),depth)
    return a+k*c,b+k*d


def certify(data):
    # Logarithms of Z can have a common bulk term subtracted.
    k,d,L=[data[s] for s in ("rank","dimension","length")]
    need(all(type(z) is int for z in (k,d,L)) and k>=1 and d>=2 and L>0,"dimensions")
    if "parameters" in data:
        pars=data["parameters"]
        need(isinstance(pars,list) and len(pars)==4 and all(type(y) is int and y>0
             for y in pars) and pars[0]>=2,"parameters")
        coeff=budget(k,d,*pars)
        need(coeff is not None,"power too small")
    else:
        coeff=search(k,d) if k<=3 else simple(k,d)
    def pair(x):
        need(len(x)==2 and all(type(q) is str for q in x),"string endpoints")
        lo,hi=map(Q,x)
        need(lo<=hi,"reversed interval")
        return lo,hi
    corners=[pair(v) for v in data["corners"]]
    need(len(corners)==d+1,"corner count")
    center=pair(data["center"])
    bounds=[sum(comb(d,j)*x[a] for j,x in enumerate(corners))-
            2**d*center[1-a] for a in (0,1)]
    need(bounds[1]>=0,"inconsistent with separate convexity")
    lows=log_enclosure(Q(2*k-1,2))[1]
    highs=log_enclosure(Q(2*k+1,2))[0]
    linear=[]
    for u,v in zip(corners,corners[1:]):
        lo,hi=(3*u[0]-v[1])/2,(3*u[1]-v[0])/2
        need(hi>=0,"inconsistent with a trace in the short direction")
        linear.append(lo>=lows and hi<=highs)
    curve=bounds[1]*coeff["den"]<=1
    ok=curve and all(linear)
    return dict(status="SUFFICIENT" if ok else "INCONCLUSIVE",parameters=coeff,
                curvature=curve,rank_checks=linear,
                curvature_upper=str(bounds[1]),
                gap_lower_rational=str(log_enclosure(Q(2))[0]/L) if ok else None)


def checks():
    combos=0
    for k in (1,2,3,4):
        for d in range(2,6):
            for r in ([simple(k,d),search(k,d)] if k<=3 else [simple(k,d)]):
                need(r["den"]==independent(k,d,*[r[t] for t in ("r","m","b","h")]),
                     "independent constant")
                combos+=1
    powers=0
    for a in range(36):
        x=Q(a,16)
        need(abs(int(x>=Q(1,2))-3*x*x+2*x**3)<=4*x*(1-x)**2,"rounding")
        for j in range(1,20):
            rest=sum((j-2-u)*x**u for u in range(j-2))
            need(x**j==x+(j-1)*x*(x-1)+x*(x-1)**2*rest,"expansion")
            powers+=1
    tails=0
    for row in combinations_with_replacement(range(5),7):
        if not row[-1]:
            continue
        x=[Q(a,row[-1]) for a in row[::-1]]
        for k in range(1,6):
            w=sum(x[k:])
            for m in (1,3,6):
                actual=ext["elementary"]([q**m for q in x],k+1)
                need(actual<=w**m*(1+w**m)**k,"exterior tail")
                tails+=1
    # Partial interpolation weights in any dimension d.
    rect=0
    for d in range(2,6):
        for p in product((Q(0),Q(1,4),Q(1,2),Q(3,4),Q(1)),repeat=d):
            z=Q(1)
            for a in p:
                z/=2*max(a,1-a)
            need(z*2**d>=1,"point mass at center")
            rect+=1
    return dict(constants=combos,polynomial=powers,tail=tails,rectangle=rect)


def fixtures():
    # A constant three-level factor times an arbitrary common bulk.
    mu=log_enclosure(Q(3))
    def entry(a):
        return [str(x+Q(-123456789123456789)*a) for x in mu]
    sample=dict(rank=3,dimension=4,length=1,corners=[entry(3**i) for i in range(5)],
                center=entry(16))
    need(certify(sample)["status"]=="SUFFICIENT","exact plateau")
    sample["center"][0]=str(Q(sample["center"][0])-Q(1,10**9))
    need(certify(sample)["status"]=="INCONCLUSIVE","large noise")
    sample["center"]=entry(16)
    sample["rank"]=2
    need(certify(sample)["status"]=="INCONCLUSIVE","false rank")


def main():
    import sys
    if len(sys.argv)>1:
        need(len(sys.argv)==2,"expected one input file")
        print(json.dumps(certify(json.loads(Path(sys.argv[1]).read_text("utf-8-sig"))),
                         indent=2))
        return
    out=checks()
    fixtures()
    table=[search(k,d) for d in (2,4) for k in (1,2,3)]
    print(json.dumps(dict(status="PASS",checks=out,optimized_examples=table),indent=2))


if __name__=="__main__":
    main()
