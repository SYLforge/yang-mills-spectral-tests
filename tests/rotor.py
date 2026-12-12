"""Rational barriers for the ground-state logarithm. Standard library only."""
from fractions import Fraction as Q
import json
from pathlib import Path
import runpy

loops = runpy.run_path(str(Path(__file__).with_name("rotor_loops.py")))
need = loops["need"]


def constants(seq, order, t, r, w):
    """Upper bounds at the effective coupling t, including distance weights."""
    b = {(j, int(n)): Q(c)*t**j for j in range(1, order+1)
         for n, c in seq[j]["links"].items()}

    def total(f):
        return sum(x*f(j,n) for (j,n), x in b.items())

    B = total(lambda j,n: 1)
    M = total(lambda j,n: n)
    T = total(lambda j,n: n*n)
    p = total(lambda j,n: j)
    u = p - t/4
    e1 = e2 = ed = Q(0)
    for (i,n), x in b.items():
        for (j,l), y in b.items():
            if i+j > order:
                e1 += x*y*(n+l-1)
                e2 += x*y*((n+l-1)**2+1)
                ed += x*y*(n+l-1)*(i+j)
    need(2*M < 3, "scalar contraction")
    g = e1/(3-2*M)
    C = e2 + 2*g*T
    D = ed + 2*g*total(lambda j,n: j*n)
    row = 6*r - (4*M*r+2*r*r+C+3*w)
    entry = (3-t)*w - (4*u*r+2*w*r+D)
    need(min(row,entry)>0, "bootstrap barrier")
    need(M+r < Q(5,4), "weighted contraction")
    return dict(t=t,r=r,w=w,B=B,M=M,T=T,p=p,u=u,e1=e1,e2=e2,ed=ed,g=g,C=C,D=D,
                row=row,entry=entry,rate=3-2*(M+r))


def angles(t,r,w,B,M,p,u,e1,g,C,D,kappa,alpha,**_):
    """Unweighted residual estimates and physical-sector conclusions."""
    need(M+r < Q(7,6), "temporal rate")
    h = e1 + 2*g*M
    cut = (3*w+4*p*r+2*D)/(6-2*(M+r))
    sub = (2*(M+r)*cut+4*p*r+2*D-h)/6
    off = (4*M*r+2*r*r+C-h)/6
    tail = B-t/3+g
    # sqrt(3) > 1.732 and exp(2 tail) <= 1/(1-2 tail).
    need(0<tail<Q(1,2) and Q("1.732")**2<3, "one-site tail")
    need(0<kappa<(Q("1.732")-tail)**2, "Poincare gap")
    need(0<alpha<1 and 4*(1-2*tail)**2*alpha**2>kappa, "linear variance")
    saving = (1-alpha)*t
    d = 2*(M-B+off-saving)/kappa
    s = 2*(2*p-B+sub-saving/3)/kappa
    z = 2*(u+w-saving/12)/kappa
    need(0<z<s<d<1, "conditional angles")
    phys = kappa*(4-3*s-d*(1+z))/4
    pair = kappa*(1-s)/4
    many = kappa*(1-d)/4
    return dict(cut=cut,sub=sub,off=off,tail=tail,kappa=kappa,alpha=alpha,
                d=d,s=s,z=z,phys=phys,pair=pair,many=many)


rows = [
    (2, Q(1,2), Q(".26"), Q(".09"), Q("2.91"), Q(".91")),
    (2, Q(51,100), Q(".32"), Q(".11"), None, None),
    (4, Q(2,3), Q(".125"), Q(".037"), Q("2.926"), Q(".90")),
    (4, Q(17,25), Q(".2"), Q(".059"), None,None),
]


# Transparent rational budgets. The first two orders follow by hand.
def table():
    return {
        1: {"links": {4: Q(1,3)}},
        2: {"links": {6: Q(5,312), 8: Q(61,3744)}},
        3: {"links": {n: Q(v,10**6) for n,v in
                      zip(range(4,13,2), [1636,280,1383,3050,1478], strict=True)}},
        4: {"links": {n: Q(v,10**6) for n,v in
                      zip(range(6,17,2), [362,417,267,524,521,162], strict=True)}},
    }


def main():
    seq = loops["report"](4)
    need([seq[n]["terms"] for n in range(1,5)]==[1,25,590,28487], "term totals")
    need(seq[2]["links"]=={6:"5/312",8:"61/3744"}, "second order")
    budgets=table()
    for j in budgets:
        need(seq[j]["links"].keys()==budgets[j]["links"].keys(), "length support")
        for n,v in seq[j]["links"].items():
            need(Q(v)<=budgets[j]["links"][n], "loop majorant")
    certificates=[]
    for j,t,r,w,k,a in rows:
        bounds = constants(budgets,j,t,r,w)
        need(bounds["row"] > Q("0.0003") and bounds["entry"] > Q("0.0001"),
             "strict barrier margin")
        if k is not None:
            out = angles(**bounds,kappa=k,alpha=a)
            need(out["phys"]>2 and out["pair"]>Q(4,7) and out["many"]>Q(8,25),
                 "energy bounds")
            bounds.update(out)
        bounds = {("upper_"+key if key.isupper() else key):x for key,x in bounds.items()}
        certificates.append(dict(order=j,exact={key:str(x) for key,x in bounds.items()},
                                 display={key:round(float(x),7) for key,x in bounds.items()}))
    print(json.dumps(dict(status="PASS",loops=seq,certificates=certificates),indent=2))


if __name__=="__main__":
    main()
