"""Second proof of the tree-load bounds and exhaustive checks on small boxes.

This program shares only the two JSON certificates with the other verifiers.
It represents links by doubled midpoints. The inverse comparison uses a
polynomial with a geometric remainder. No linear solver or floating point.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
I=(1,0,0,0)
U=(115457,102333,100000,100000,150472,139973,126860,116290,
   141906,135192,123364,113093)
T=10**12


def test(b,label):
    if not b:
        raise ArithmeticError(label)


def inc(v,i,n):
    return v[:i]+(v[i]+n,)+v[i+1:]


def axis(v):
    return next(i for i,n in enumerate(v) if n%2)


def adjacent(v):
    a=axis(v)
    for d in range(4):
        if d!=a:
            for s in [-1,1]:
                middle=inc(v,d,s)
                yield inc(middle,d,s)
                yield inc(middle,a,-1)
                yield inc(middle,a,1)


TOUCH=set(adjacent(I))


def boundary(tree):
    points={tuple(2*q for q in x) for x in tree}
    todo=[next(iter(points))]
    seen=set()
    cut=set()
    pairs=0
    while todo:
        r=todo.pop()
        if r in seen:
            continue
        seen.add(r)
        for i,d in product(range(4),(-1,1)):
            e=inc(r,i,2*d)
            if e in points:
                pairs+=1
                todo.append(e)
            else:
                cut.add(inc(r,i,d))
    test(len(tree)==len(points)==len(seen) and pairs==2*len(points)-2,"connected tree")
    test(I in cut and len(cut)==6*len(points)+2,"cut count")
    grouped=defaultdict(list)
    edges=sorted(cut-{I})
    for j,e in enumerate(edges+[I]):
        for i,d in product(range(4),(-1,1)):
            if e[i]%2==0:
                grouped[inc(e,i,d)].append(j)
    rows=[[] for _ in edges]
    for pair in grouped.values():
        test(len(pair)==2,"crossing count")
        a,b=pair
        if b<len(rows):
            rows[a].append(b)
            rows[b].append(a)
    test(all(5<=len(row)==len(set(row))<=6 for row in rows),"cut adjacency")
    return edges,rows


def canonical(v,t,k):
    x=v[0] if t!=2 else min(v[0],2-v[0])
    fixed=sorted(v[1:1+k])
    free=sorted(-abs(z) for z in v[1+k:])
    return (x,*fixed,*free)


def sortkey(v):
    return tuple(z//2 for z in v)+tuple((z+1)//2 for z in v)


def number(v,t,k):
    def multinomial(s):
        count=factorial(len(s))
        for q in Counter(s).values():
            count//=factorial(q)
        return count
    return (multinomial(v[1:1+k])*multinomial(v[1+k:])*
            2**(sum(z!=0 for z in v[1+k:])+int(t==2 and v[0]!=1)))


def compare(b,rows):
    # Y approximates (I-A/8)^(-1)b with denominator D. Add a scalar
    # tail so that (8I-A)Y >= 8D b, then check that inequality as well.
    y=b.copy()
    d=1
    for _ in range(119):
        d*=8
        y=[d*c+sum(y[j] for j in r) for c,r in zip(b,rows)]
    tail=4*3**120*max(b)*d//4**120
    v=[p+tail for p in y]
    test(all(8*v[i]-sum(v[j] for j in rows[i])>=8*d*b[i] for i in range(len(b))),
         "series remainder")
    return d,v


def site_valid(j,t,k,x):
    if j<0:
        sides=[(-4,0),(0,4),(-1,2)]
        ranges=[sides[t]]+[(-4,0)]*k+[(-1,1)]*(3-k)
    else:
        # Coordinates within an actual length-12 slab. The nearest
        # end has time zero and the interior sites have times 1,...,11.
        if j<5:
            time=1-(x[0]) if j==0 else (j+1)//2-x[1] if j%2 else j//2+x[0]
            if not 1<=time<=11:
                return False
        if j in (5,6):
            radius=2 if j==5 else 3
            return (-radius<=x[0]<=radius+1 and max(map(abs,x[1:]))<=radius)
        return max(map(abs,x))<=3 and all(abs(w)<=2 for w in x[2:])
    return all(a<=v<=b for v,(a,b) in zip(x,ranges))


def replay(row,j):
    t,k=row["kind"]
    labels=set()
    networks=[]
    f=0
    for weight,tree in row["trees"]:
        test(weight>0 and all(site_valid(j,t,k,v) for v in tree),"geometry")
        edges,rows=boundary(tree)
        tab=[canonical(e,t,k) for e in edges]
        networks.append((weight,tab,rows))
        labels.update(tab)
        f+=weight
    test(len(labels)==len(row["dual"]) and min(row["dual"])>0,"orbits")
    p=dict(zip(sorted(labels,key=sortkey),row["dual"]))
    amount=Counter()
    for weight,tab,rows in networks:
        den,x=compare([p[z] for z in tab],rows)
        for z,q in zip(tab,x):
            amount[z]+=weight*q
    for tag,used in amount.items():
        cap=den*T*p[tag]*number(tag,t,k)
        test(used*7<=cap*8 if tag in TOUCH else used<=cap,"capacity")
    return f


def box(f,side):
    # Build every active link and its type, using the actual endpoints.
    inside=set(product(range(side),repeat=4))
    depth={p:sum(c in (0,side-1) for c in p) for p in inside}
    links={}
    for x in inside:
        c=tuple(2*v for v in x)
        for i,r in product(range(4),(-1,1)):
            y=inc(x,i,r)
            k=depth[x]-int(x[i] in (0,side-1))
            kind=0 if y not in inside else (1 if depth[x]!=depth[y] else 2)
            z=inc(c,i,r)
            test(links.setdefault(z,4*kind+k)==4*kind+k,"link type")
    seen=set()
    for e,t in links.items():
        others=sorted(links[w] for w in adjacent(e) if w in links)
        seen.add((t,tuple(others)))
    z=Q(13,12)
    for t,w in seen:
        loss=Q(sum(U[v] for v in w),8*U[t])
        b=1+Q(f[t],T)-Q(len(w),56)
        test(b-loss>Q(1,100) and b-loss*(z+1/z)/2>Q(1,400),"physical box")
    test(len(seen)==30,"type counts")
    return len(links)


def read(name):
    data=json.loads((ROOT/(name+"_trees.json")).read_text("ascii"))
    test(data["scale"]==T,"scale")
    return data["classes"]


def main():
    r=read("boundary")
    test([row["kind"] for row in r]==[list(divmod(i,4)) for i in range(12)],"order")
    f=[replay(row,-1) for row in r]
    boxes={n:box(f,n) for n in (5,6,9)}
    s=read("slab")
    test([w["kind"] for w in s]==[[0,0],[2,1],[1,0],[2,1],[1,0],[2,0],[2,0]],"slab kinds")
    g=[replay(row,j) for j,row in enumerate(s)]
    test(all(x*1000>=T*y for x,y in zip(g,[910,1510,1560,1720,1720,1743,1759])),
         "slab load")
    print(json.dumps(dict(status="PASS",classes=len(r+s),trees=sum(len(w["trees"]) for w in r+s),
                          links_by_size=boxes,series_terms=120,box_types=30),indent=2))


if __name__=="__main__":
    main()
