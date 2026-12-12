"""Periodic two-dimensional Ising check, using Arb and a direct small row matrix.

At exp(2K) = u > 1 and zero field, all weights below are divided by the
ferromagnetic weight per bond. This common bulk factor cancels from the test.
The closed product is Eq. (146) in arXiv:cond-mat/0104398.
"""
from flint import arb, ctx
from pathlib import Path
import runpy
import json

base = runpy.run_path(str(Path(__file__).with_name("exterior.py")))
need=base["need"]
Q=base["Q"]


def number(q):
    q=Q(q)
    return arb(q.numerator)/q.denominator


def gammas(n,u):
    t=number(u)
    sh=(t-1/t)/2
    v=sh+1/sh
    # The signed even zero mode is positive above critical temperature.
    g=[((t+1)/(t*(t-1))).log()]
    for i in range(1,n+1):
        g.append((v-number(Q(i,n)).cos_pi()).acosh())
    y=g+g[-2:0:-1]
    need(len(y)==2*n,"mode count")
    return y


def partition(n,m,u,g=None):
    """n spins per row and m rows. Parallel bonds for side two."""
    if g is None:
        g=gammas(n,u)
    t=number(u)
    sh=(t-1/t)/2
    prefactor=((2*sh).log()*(n*m)/2-(n*m)*t.log()).exp()/2
    z=arb(0)
    for parity in [1,0]:
        f,h=arb(1),arb(1)
        for a in g[parity::2]:
            e=(m*a/2).exp()
            f*=e+1/e
            h*=e-1/e
        z+=f+h if parity else f-h
    return z*prefactor


def brute(n,m,u):
    # Integer row transfer. Restore the common normalization at the end.
    states=range(1<<n)
    def walls(i):
        return (i^(((i<<1)&((1<<n)-1))|(i>>(n-1)))).bit_count()
    x=[[u**(2*n-walls(i)-(i^j).bit_count()) for j in states] for i in states]
    y=x
    for _ in range(m-1):
        y=[[sum(y[i][a]*x[a][j] for a in states) for j in states] for i in states]
    return number(Q(sum(y[i][i] for i in states),u**(2*m*n)))


def data(n,ratio,u):
    length=n*ratio
    g=gammas(length,u)
    a,b,c=[partition(length,z*n,u,g) for z in (1,2,3)]
    purity=b/a**2
    e=(1-3*purity+2*c/a**3)/6
    return purity,e


def report(length):
    threshold=base["constants"](2,2)["den"]
    out=[]
    for r in range(1,12):
        purity,value=data(length,r,3)
        need(value>0 and value.rad()<value.lower()/10**30,"insufficient precision")
        need(abs(purity-number(Q(1,2)))<number(Q(1,10**33)),"rank-one control")
        closed=threshold*value
        need(closed<1 or closed>1,"threshold straddle")
        out.append(dict(side=r*length,first=purity.str(60),third=value.str(20),
                        scaled=closed.str(20),passes=bool(closed<1)))
    return dict(base=length,rows=out,passes=all(x["passes"] for x in out))


def main():
    ctx.prec=384
    count=0
    for n in range(2,6):
        for m in (2,3,5,8):
            for u in (2,3):
                a=partition(n,m,u)
                b=brute(n,m,u)
                need(a.overlaps(b) and (a-b).abs_upper()<number(Q(1,10**80)),
                     "row matrix disagrees")
                count+=1
    tests=[report(n) for n in (112,113,128)]
    need([x["passes"] for x in tests]==[False,True,True],"unexpected decisions")
    need([x["side"] for x in tests[0]["rows"] if not x["passes"]]==[1120,1232],
         "failed rows")
    print(json.dumps(dict(status="PASS",precision=ctx.prec,small_matrices=count,
                          exp_twice_coupling=3,cases=tests),indent=2))


if __name__=="__main__":
    main()
