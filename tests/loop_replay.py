"""Cross-check of the loop bound via path pairs and a twisted determinant.

Requires python-flint. Independent of the rational program's walk recursion,
convolution table, grids and local Bessel series.
"""
from collections import Counter, defaultdict
from itertools import product,combinations
from math import comb
import json
from flint import arb as A,ctx


def check(condition,label):
    if not condition:
        raise RuntimeError(label)


def minimum(*xs):
    y=A(xs[0])
    for x in xs[1:]:
        y=y.min(A(x))
    return y


def maximum(xs):
    y=A(0)
    for x in xs:
        y=y.max(A(x))
    return y


def pair_count():
    """Meet at a midpoint on the base torus. Count independent edge subsets."""
    dirs=(1,-1,2,-2,3,-3)
    verts=list(product(range(4),repeat=3))
    def nb(v,u):
        x=list(v)
        i=abs(u)-1
        x[i]=(x[i]+(1 if u>0 else -1))%4
        return tuple(x)
    def e(v,u):
        x=v if u>0 else nb(v,u)
        return (16*x[0]+4*x[1]+x[2])*3+abs(u)-1
    # Integers here encode sets of edges.
    conf=[0]*192
    for x in verts:
        for a,b in combinations((1,2,3),2):
            face=[e(x,a),e(x,b),e(nb(x,a),b),e(nb(x,b),a)]
            bits=sum(1<<v for v in face)
            for j in face:
                conf[j]|=bits
    def independent(v):
        if v==0:
            return 0
        # Branch on a vertex of a largest closed neighborhood.
        x=v
        ix=0
        best=0
        while x:
            b=x&-x
            j=b.bit_length()-1
            x-=b
            c=(v&conf[j]).bit_count()
            if c>best:
                best,ix=c,j
        if best<=1:
            return v.bit_count()
        return max(independent(v^(1<<ix)),1+independent(v&~conf[ix]))
    hist=Counter()
    for m in range(2,6):
        paths=defaultdict(list)
        for word in product(dirs,repeat=m):
            if any(a==-b for a,b in zip(word,word[1:])):
                continue
            v=(0,0,0)
            once=occupied=sites=parity=0
            for u in word:
                sites|=1<<(e(v,1)//3)
                j=e(v,u)
                i=j%3
                if (j//3)//(4**(2-i))%4==3:
                    parity^=1<<i
                mask=1<<j
                once=(once|mask)^(occupied&mask)
                occupied|=mask
                v=nb(v,u)
            sites|=1<<(e(v,1)//3)
            paths[v].append((word[0],word[-1],sites,once,occupied,parity))
        for cand in paths.values():
            for x,y in combinations(cand,2):
                if x[0]==y[0] or x[1]==y[1]:
                    continue
                available=(x[3]&~y[4])|(y[3]&~x[4])
                r=2*m-(x[2]|y[2]).bit_count()
                h=(x[5]^y[5]).bit_count()
                hist[2*m,h,r,independent(available)]+=2
    check(all(v%6==0 for v in hist.values()),"direction symmetry")
    return hist


def frequencies(t):
    # Logarithmic determinant and its logarithmic derivative at t.
    # The four Fourier types correspond to the number of antiperiodic axes.
    U=[]
    D=[]
    for k in range(4):
        g=128*(1-t*t).log()
        d=-256*t*t/(1-t*t)
        for ix in product(range(4),repeat=3):
            z=sum(2*(A(2*i+(j<k))/4).cos_pi()
                  for j,i in enumerate(ix))
            p=1-t*z+5*t*t
            g+=p.log()
            d+=(10*t*t-t*z)/p
        U.append(-g/2)
        D.append(-d/2)
    return transform(U,True),transform(D,True)


def transform(x,invert=False):
    y=[]
    for c in (0,1,3,7):
        y.append(sum((-1)**((c&h).bit_count())*x[h.bit_count()]
                     for h in range(8))/(8 if invert else 1))
    return y


def locals_at_endpoint():
    B=A(3)/4
    def u(j,v):
        return v.bessel_i(j+1)/v.bessel_i(1)
    t,a,b,theta=[A(x) for x in (".183255",".568",".243",".698")]
    mp=A("1.109")
    ds=[A(x) for x in ("2","2",".608",".249",".111")]
    check(t>u(1,B) and a>u(1,4*B) and b>u(2,4*B),"Bessel check")
    check(theta>2*(B/(4*u(1,B)))**2/3,"repeated vertices")
    def dev(k,r):
        denom=A(1)
        num=A(0)
        for j in range(1,29):
            q=(j+1)*u(j,3*B)**k
            denom-=q*(j+1)*u(j,B)
            v=sum((i+1)*u(i,B) for i in range(abs(j-r),j+r+1,2))
            w=(j+1)*u(j,B)*(r+1)*u(r,B)
            num+=q*v.max(w)
        # The bound for the earlier cutoff 18 suffices.
        return (num+A("1e-25"))/(denom-A("1e-25"))
    check(1+3*u(2,B)+dev(4,2)<mp,"four-link second moment")
    check(all(dev(k,1)<ds[k] for k in (2,3,4)),"four-link mean")
    return t,a,b,theta,mp,ds


def build(hist,par):
    t,a,b,v,mp,ds=par
    u,d=frequencies(t)
    entries=[]
    def line(seq):
        mx=seq[-1]
        k=len(seq)-1
        return mx,k*maximum((seq[i]-mx)/(k-i) for i in range(k))
    def spec(r,k,m):
        return line([minimum(1,4*v**r*(a*a)**j/m) for j in range(k+1)])
    for (n,h,r,k),visits in hist.items():
        wt=64*visits*t**n/(2*n*comb(3,h))
        u[h]-=wt
        d[h]-=n*wt
        if (n,h)==(4,0):
            def sq(mu):
                return line([minimum(1,(mu+dev)**2/mp) for dev in ds])
            entries.append((h,wt*mp,4*wt*mp,sq(0),sq(2*t),True))
        else:
            m=maximum([(1+3*b**k)*v**r,(1+3*b)*v**max(2,r),
                       4*v**max(4,n//2,r)])
            p=spec(r,k,m)
            entries.append((h,wt*m,n*wt*m,p,p,False))

    # Subdivide by exact low coefficients of the determinant. A second
    # recurrence gives the traces of B^n without lifting the walks.
    bands={12:[],16:[],20:[],26:[],36:[]}
    P=[]
    for k in range(4):
        parts=Counter()
        for ix in product(range(4),repeat=3):
            real=sum([2,0,-2,0][i] for i in ix[k:])
            irr=sum([1,-1,-1,1][i] for i in ix[:k])
            parts[real,irr]+=1
        sums=[A(128)*(1+(-1)**n) for n in range(52)]
        for (x,y),count in parts.items():
            z=x+y*A(2).sqrt()
            p,q=A(2),z
            for n in range(2,52):
                p,q=q,z*q-5*p
                sums[n]+=count*q
        P.append(sums)
    for n in range(2,52,2):
        vals=transform([s[n] for s in P],True)
        if n<=10:
            for h,w in enumerate(vals):
                obs=sum(64*c for key,c in hist.items() if key[:2]==(n,h))
                check((w*comb(3,h)).unique_fmpz()==obs,"walk count")
        else:
            bands[max(x for x in bands if x<=n)].append((n,vals))
    for lo in (*bands,52):
        def K(r):
            return max(0,(lo+3-2*r)//4)
        dec=range(1+lo//2)
        m=maximum(v**r*(1+3*b**K(r)) for r in dec)
        ls=[spec(r,K(r),m) for r in dec]
        line2=tuple(maximum(z) for z in zip(*ls))
        for h in range(4):
            if lo==52:
                val,num=u[h],d[h]
            else:
                val=sum(ws[h]*t**n/(2*n) for n,ws in bands[lo])
                num=sum(ws[h]*t**n/2 for n,ws in bands[lo])
                u[h]-=val
                d[h]-=num
            check(val>0 and num>0,"positive weights")
            entries.append((h,m*val,m*num,line2,line2,False))
    return entries

def evaluate(rows,par):
    mp,ds=par[-2:]
    masses=transform([sum(x[1] for x in rows if x[0]==h) for h in range(4)])
    lengths=transform([sum(x[2] for x in rows if x[0]==h) for h in range(4)])
    # Postmark: integral from 0 to 1 of exp(x*U)-1.
    tail=transform([(u.exp()-1)/u-1 for u in masses],True)
    der=transform([l*((u-1)*u.exp()+1)/(u*u)
                   for l,u in zip(lengths,masses)],True)
    out=[]
    for mask in (0,1,3,7):
        pack=[]
        for h,w,l,a,b,sq in rows:
            if h==mask.bit_count():
                pack.append((w,l/w,A(0),a,sq))
            mult=Counter((i^mask).bit_count() for i in range(8) if i.bit_count()==h)
            x=sum(v*tail[j] for j,v in mult.items())
            y=sum(v*der[j] for j,v in mult.items())
            z=sum(v*der[j]/(64 if j else 192) for j,v in mult.items())
            pack.append((x*w,l/w+y/x,z/x,b,False))
        price=A(0)
        for w,n,p,(a,b),sq in pack:
            for v,m,q,(c,d),sq2 in pack:
                denom=64 if mask else 192
                cap=minimum(1,a+b*(p+m/denom),c+d*(q+n/denom))
                if sq and sq2:
                    cap=cap.min((1+(12*ds[3]**2+179*ds[4]**2)/mp)/192)
                price+=w*v*cap
        out.append(price)
    return out


def main():
    ctx.prec=288
    par=locals_at_endpoint()
    hist=pair_count()
    check(sum(hist.values())==315780 and len(hist)==44,"pair histogram")
    rows=build(hist,par)
    v=evaluate(rows,par)
    for x,s in zip(v,(".01956",".00320",".000561",".000217")):
        check(x<A(s),"sector")
    total=sum(comb(3,i)*x*x.sqrt() for i,x in enumerate(v))
    check(total<A(".003322"),"short tail")
    h=A(".003322")
    for z in (".17934",".21815",".26989"):
        y=A(z)**3
        check((1+h)**6<2 and 4*(1+y).log()-3*(1+y**(A(4)/3)).log()
              >6*(1+h).log(),"propagation")
        h=y
    check(2*(1+h).log()<A(".039"),"rectangular loss")
    print(json.dumps(dict(status="PASS",precision=ctx.prec,
                     rooted=sum(hist.values()),short_classes=len(hist),
                     costs=[x.str(17) for x in v],
                     third_moment=total.str(17)),indent=2))


if __name__=="__main__":
    main()
