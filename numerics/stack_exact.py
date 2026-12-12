"""Rigorous character sums for decoupled two-dimensional Wilson tori."""
from math import gcd
import json
from flint import arb, ctx


def need(ok,label):
    if not ok:
        raise ArithmeticError(label)


def stack(dims,coupling,shift=1,bits=240,terms=90):
    ctx.prec=bits
    b=arb(coupling)
    nx,ny,nz,nt=dims
    need(min(dims)>=2 and terms>=2 and b>0,"positive stack inputs")
    area=ny*nt
    mult=gcd(nx,shift)
    cycle=nx//mult
    i1=b.bessel_i(1)
    coeff=[b.bessel_i(j+1)/i1 for j in range(1,terms)]
    q=b/(b+arb(3)/2)
    def logz(a):
        # I_{j+1}(b)/I_1(b) <= q^j for j>=1, by the Riccati bound.
        tail=q**(a*terms)/(1-q**a)
        z=1+sum(l**a for l in coeff)+arb(0,tail.upper())
        need(z>0,"trace")
        return z.log()
    ratio=nz*(mult*logz(area*cycle)-nx*logz(area))
    deficit=(1-ratio.exp())/2
    if cycle!=1:
        need(ratio<0 and deficit>0 and deficit<arb(1)/2,"nontrivial shift")
    else:
        need(ratio.contains(0) and deficit.contains(0),"trivial shift")
    return ratio,deficit


def periodic(dims,coupling,terms=90,bits=240):
    """Periodic mean and the endpoint metric. The bulk factor cancels in the variance."""
    ctx.prec=bits
    b=arb(coupling)
    nx,ny,nz,nt=dims
    area=ny*nt
    need(b>0 and min(dims)>=2 and nt>=4 and nt%2==0,"parameters")
    vals=[b.bessel_i(j+1) for j in range(terms+1)]
    r=vals[1]/vals[0]
    sums=[arb(0),arb(0),arb(0)]
    for j in range(terms):
        p=(vals[j]/vals[0])**area
        d=j/b+vals[j+1]/vals[j]-r
        sums[0]+=p
        sums[1]+=p*d
        sums[2]+=p*d*d
    # Bound |d_j| <= j/b + 1. Sum the resulting geometric moments.
    q=(b/(b+arb(3)/2))**area
    q0=q**terms/(1-q)
    q1=q0*q/(1-q)
    q2=q1*(1+q)/(1-q)
    a=1+terms/b
    tails=[q0,a*q0+q1/b,a*a*q0+2*a*q1/b+q2/(b*b)]
    v0,v1,v2=[s+arb(0,t.upper()) for s,t in zip(sums,tails)]
    mean=r+v1/v0
    metric=nx*nz*(ny*b)**2*(v2/v0-(v1/v0)**2)
    need(0<mean<1 and metric>0,"positive periodic statistics")
    return mean,metric


def main():
    dims=[3,2,2,4]
    rows=[]
    for b in ("2","4","6","8"):
        x,d=stack(dims,b)
        u,v=stack(dims,b,-1,bits=300,terms=140)
        need(x.overlaps(u) and d.overlaps(v),"independent truncations")
        mean,metric=periodic(dims,b)
        other=periodic(dims,b,terms=140,bits=300)
        need(mean.overlaps(other[0]) and metric.overlaps(other[1]),"periodic tails")
        if b=="6":
            need(4*d>metric and metric<arb("0.223") and 4*d>arb("0.972"),
                 "endpoint counterexample")
        rows.append(dict(beta=b,log_ratio=x.str(20),deficit=d.str(20),
                         periodic_plaquette=mean.str(20),metric00=metric.str(20)))
    stack(dims,"6",3)
    return dict(status="PASS",dimensions=dims,active_orientation="yt",rows=rows)


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
