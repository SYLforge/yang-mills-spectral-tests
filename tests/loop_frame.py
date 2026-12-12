"""Rational bounds for the SU(2) loop-frame estimate on a 4^3 section.

Only ordinary Python 3.12 is needed. The Haar-pairing identity, quadratic
form comparison, conditioning arguments and rectangular induction are in
the manuscript. No simulated data are read.
"""
from collections import Counter,defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations,product
from math import comb,factorial,isqrt
from pathlib import Path
import json
import runpy


def need(test,key):
    if not test:
        raise ArithmeticError(key)


SCALE=10**15
END=400
DEPTH=10
TERMS=24
ZERO=Q(0)
ONE=Q(1)


def up(x):
    return Q(-(-x*SCALE//1),SCALE)


def sqrt_up(x):
    a=x*SCALE*SCALE
    v=isqrt(a.numerator//a.denominator)+1
    return Q(v,SCALE)


# Bessel series with the leading (x/2)^k/k! factored out.
@lru_cache(None)
def series(k,x):
    t=s=ONE
    for j in range(1,25):
        t*=x*x/(4*j*(k+j))
        s+=t
    q=x*x/(4*25*(k+25))
    need(0<q<1,"Bessel ratio")
    return s,s+t*q/(1-q)


@lru_cache(None)
def interval(n,x):
    u,v=series(n+1,x)
    a,b=series(1,x)
    c=(x/2)**n/factorial(n+1)
    return c*u/b,c*v/a


def local():
    """Constants uniform through beta=3/4, using monotonicity proved in the note."""
    beta=Q(3,4)
    t,a,b,theta=map(Q,(".183255",".568",".243",".698"))
    need(interval(1,beta)[1]<t and 5*t<1,"temporal activity")
    need(Q(2,3)*(beta/(4*interval(1,beta)[0]))**2<theta<1,"visits")
    need(interval(1,4*beta)[1]<a and interval(2,4*beta)[1]<b,
         "conditional moments")
    nmax=18
    # All errors from j>18 are bounded by the same geometric majorant.
    j=nmax+1
    q=(Q(9,8)/(j+2))**2*Q((j+2)**2,(j+1)**2)
    tail=3*(j+1)**2*(Q(9,8)**j/factorial(j+1))**2/(1-q)
    need(q<1 and tail<Q(1,10**25),"angular remainder")
    f=[ONE]+[up(interval(i,beta)[1]) for i in range(1,nmax+3)]
    g=[ONE]+[up(interval(i,3*beta)[1]) for i in range(1,nmax+1)]
    def deviation(k,r):
        den=1-tail
        num=tail
        for j in range(1,nmax+1):
            den-=(j+1)**2*g[j]**k*f[j]
            z=sum((i+1)*f[i] for i in range(abs(j-r),j+r+1,2))
            v=(j+1)*f[j]*(r+1)*f[r]
            num+=(j+1)*g[j]**k*max(z,v)
        need(den>0,"positive denominator")
        return num/den
    delta=[Q(2),Q(2),Q(".608"),Q(".249"),Q(".111")]
    mp=Q("1.109")
    for i in (2,3,4):
        need(deviation(i,1)<delta[i],"plaquette mean")
    need(1+3*f[2]+deviation(4,2)<mp,"plaquette second moment")
    return t,a,b,theta,delta,mp


def shift(x,d,L):
    a=d//2
    y=list(x)
    y[a]=(x[a]+1-2*(d%2))%L
    return tuple(y)


def lattice():
    vertices=list(product(range(4),repeat=3))
    links={(x,i):3*v+i for v,x in enumerate(vertices) for i in range(3)}
    touch=[set() for _ in links]
    basecolors=[0,2,3]
    add=[[0,1,2],[1,0,3],[2,3,0]]
    colors=[]
    for x in vertices:
        for a in range(3):
            c=basecolors[a]
            for i in range(3):
                if x[i]%2:
                    c^=add[a][i]
            colors.append(c)
    for x in vertices:
        for a,b in combinations(range(3),2):
            p=[links[x,a],links[x,b],links[shift(x,2*a,4),b],links[shift(x,2*b,4),a]]
            need(len({colors[i] for i in p})==4,"coface coloring")
            for i in p:
                touch[i].update(p)
    need(all(len(s)==13 for s in touch),"neighbors")
    nbr={}
    for x in vertices:
        for d in range(6):
            y=shift(x,d,4)
            a=d//2
            z=y if d%2 else x
            nbr[x,d]=(y,links[z,a],(1<<a) if z[a]==3 else 0)
    return nbr,touch


def short_counts(limit):
    """First dart fixed. Rotations, translations and reflections supply all others."""
    nbr,touch=lattice()
    root=(0,0,0)
    hist=Counter()
    edges=[]
    def visit(x,prev,seen,h):
        n=len(edges)
        if x==root and prev!=1:
            cnt=Counter(edges)
            available={e for e,c in cnt.items() if c==1}
            def alpha(v):
                if not v:
                    return 0
                i=next(iter(v))
                return max(1+alpha(v-touch[i]),alpha(v-{i}))
            k=alpha(available)
            hist[n,h.bit_count(),n-len(seen),k]+=1
        if n==limit or n+sum(min(t,4-t) for t in x)>limit:
            return
        for d in range(6):
            if (prev^1)==d:
                continue
            y,e,bit=nbr[x,d]
            edges.append(e)
            visit(y,d,seen|{x},h^bit)
            edges.pop()
    x,e,h=nbr[root,0]
    edges.append(e)
    visit(x,0,{root},h)
    return hist


def winding(end):
    """Directed walks lifted to the 8^3 torus, tracking the last direction."""
    sites=list(product(range(8),repeat=3))
    ids={x:i for i,x in enumerate(sites)}
    targets={x:sum(t//4 for t in x) for x in product((0,4),repeat=3)}
    step=[tuple(ids[shift(x,d,8)] for d in range(6)) for x in sites]
    v=[[0]*6 for _ in sites]
    v[ids[1,0,0]][0]=1
    table=Counter()
    for n in range(2,end+1):
        z=[[0]*6 for _ in sites]
        for row,nb in zip(v,step):
            t=sum(row)
            if t:
                for d in range(6):
                    z[nb[d]][d]=t-row[d^1]
        v=z
        for x,h in targets.items():
            row=v[ids[x]]
            table[n,h]+=sum(row)-row[1]
    return table

@dataclass(frozen=True)
class Class:
    # Total weight and total length-weight for ONE fixed winding vector.
    h:int
    mass:Q
    length:Q
    solo:tuple
    mixed:tuple
    square:bool


def slope(v):
    k=len(v)-1
    a=v[k]
    b=k*max(((v[k-j]-a)/j for j in range(1,k+1)),default=ZERO)
    need(a>=0 and b>=0,"loss coefficients")
    return up(a),up(b)


def classes(counts,long,local_bounds):
    t,a,b,theta,delta,mp=local_bounds
    out=[]
    for n in range(2,DEPTH+1):
        for h in range(4):
            need(sum(v for key,v in counts.items() if key[:2]==(n,h))==long[n,h],
                 "short count does not match lift")
    need(counts[4,0,0,1]==4 and counts[4,1,0,4]==1,"four cycles")
    for (n,h,r,k),mult in sorted(counts.items()):
        square=n==4 and h==0
        if square:
            mu=mp
            solo=slope([ONE,ONE]+[min(ONE,q*q/mp) for q in delta[2:]])
            mixed=slope([ONE,ONE]+[min(ONE,(q+2*t)**2/mp) for q in delta[2:]])
        else:
            mu=max(theta**r*(1+3*b**k),theta**max(2,r)*(1+3*b),
                   4*theta**max(4,r,n//2))
            solo=mixed=slope([min(ONE,4*theta**r*a**(2*i)/mu) for i in range(k+1)])
        mass=up(mu*t**n*Q(384*mult,2*n*comb(3,h)))
        out.append(Class(h,mass,mass*n,solo,mixed,square))

    # In a long first component choose private links after fixing the rest
    # of its own list. Charging all visits except at fresh vertices pays
    # for the loss of private links. k=0 is allowed.
    ranges=[DEPTH+2,16,20,26,36,52,END+1]
    for lo,hi in zip(ranges,ranges[1:]):
        k=lambda d:max(0,(lo-2*d+3)//4)
        mu=max(theta**d*(1+3*b**k(d)) for d in range(lo//2+1))
        bound=[slope([min(ONE,4*theta**d*a**(2*i)/mu)
                      for i in range(k(d)+1)]) for d in range(lo//2+1)]
        score=tuple(max(v) for v in zip(*bound))
        for h in range(4):
            mass=length=ZERO
            for n in range(lo,hi):
                w=up(mu*t**n*Q(384*long[n,h],2*n*comb(3,h)))
                mass+=w
                length+=n*w
            if hi==END+1:
                rem=up(mu*192*(5*t)**(END+1)/(1-5*t))
                length+=rem
                mass+=up(rem/(END+1))
            if mass:
                out.append(Class(h,mass,length,score,score,False))
    return out


def conv(v,w):
    return [sum(v[i]*w[i^j] for i in range(8)) for j in range(8)]


def postmark(actions):
    # Nonempty ordered list after its first component has been marked.
    # A remainder of j components has denominator (j+1)!.
    U=[sum(q.mass for q in actions if q.h==h.bit_count()) for h in range(8)]
    L=[sum(q.length for q in actions if q.h==h.bit_count()) for h in range(8)]
    u,l=sum(U),sum(L)
    need(u<1,"series tail")
    tail=[ZERO]*8
    ell=[ZERO]*8
    current=[ONE]+[ZERO]*7
    for j in range(1,TERMS+1):
        y=conv(current,L)
        current=conv(current,U)
        for h in range(8):
            tail[h]+=up(current[h]/factorial(j+1))
            ell[h]+=up(j*y[h]/factorial(j+1))
    for h in range(8):
        tail[h]+=up(2*u**(TERMS+1)/factorial(TERMS+2))
        ell[h]+=up(2*l*u**TERMS/factorial(TERMS+1))
    return tail,ell


def block(h,actions,post,data):
    # For zero total homology, group together all first-component
    # orientations of the same Hamming weight before using symmetry.
    t,a,b,theta,delta,mp=data
    rest,rl=post
    rows=[]
    for q in actions:
        if q.h==h.bit_count():
            rows.append((q.mass,q.length,ZERO,*q.solo,q.square))
        S=L=I=ZERO
        for j in range(8):
            if j.bit_count()!=q.h:
                continue
            v=h^j
            S+=rest[v]
            L+=rl[v]
            I+=rl[v]/(192 if v==0 else 64)
        rows.append((up(q.mass*S),up(q.length*S+q.mass*L),up(q.mass*I),
                     *q.mixed,False))
    def half(row,other):
        mass,ln,inner,x,y,_=row
        return (x*mass+y*inner)*other[0]+y*mass*other[1]/(192 if not h else 64)
    B=ZERO
    pp=(1+12*min(ONE,delta[3]**2/mp)+179*min(ONE,delta[4]**2/mp))/192
    for i,p in enumerate(rows):
        for j in range(i+1):
            q=rows[j]
            bound=min(p[0]*q[0],half(p,q),half(q,p))
            if p[-1] and q[-1]:
                bound=min(bound,pp*p[0]*q[0])
            B+=(1 if i==j else 2)*up(bound)
    return B

def compute():
    data=local()
    hist=short_counts(DEPTH)
    walk=winding(END)
    actions=classes(hist,walk,data)
    post=postmark(actions)
    B=[block((1<<j)-1,actions,post,data) for j in range(4)]
    h=sum(comb(3,i)*x*sqrt_up(x) for i,x in enumerate(B))
    return hist,actions,B,h


def cross():
    h=Q(".003322")
    bounds=[]
    for z in map(Q,(".17934",".21815",".26989")):
        need((1+h)**6<2,"small branch")
        need((1+h)**6*(1+z**4)**3 < (1+z**3)**4,"width growth")
        h=z**3
        bounds.append(str(h))
    need(2*(h-h*h/2+h**3/3)<Q(".039"),"loss on 6 cubed")
    earlier=runpy.run_path(str(Path(__file__).with_name("one_box.py")))
    earlier["calculus"]()
    row=earlier["finish"](3,".039")
    need(row["terminal"]==59 and Q(row["rate_lower"])>=Q(".15"),
         "propagation")
    # Use r_s <= exp(-3.2 - .15 s) for every s >= 32. At s >= 59
    # this follows from the analytic barrier with c = 3.2.
    x=row["start"]
    for s in range(3,59):
        if s>=32:
            need(x*earlier["upper_exp"](Q("3.2")+Q(".15")*s,64)
                 <earlier["N"],"short transfer tail")
        x=earlier["step"](x,s)
    need(x==row["stop"],"terminal grid check")
    return bounds,row


def main():
    hist,actions,B,h=compute()
    caps=list(map(Q,(".01956",".00320",".000561",".000217")))
    need(all(v<c for v,c in zip(B,caps)), "sector bounds")
    rounded=sum(comb(3,i)*x*sqrt_up(x) for i,x in enumerate(caps))
    need(h<rounded<Q(".003322"),"third moment")
    bounds,row=cross()
    print(json.dumps(dict(status="PASS",beta="3/4",grid=SCALE,
                 first_dart_fixed=sum(hist.values()),short_classes=len(hist),
                 activities=len(actions),winding_end=END,postmark_terms=TERMS,
                 sector_costs=[str(x) for x in B],
                 sector_ceilings=[str(x) for x in caps],
                 third_moment_upper=str(up(h)),third_with_ceilings=str(up(rounded)),
                 third_moment_display=float(up(h)),widths=bounds,
                 one_box=row),indent=2))


if __name__=="__main__":
    main()
