"""Tree and row certificate for fixed exterior links in four dimensions.

The optimization is not used in the proof. The supplied numbers can be
arbitrary positive integers satisfying the tested inequalities. Python 3.12.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product,permutations
from pathlib import Path
import json
import runpy

HERE=Path(__file__).resolve().parent
graph=runpy.run_path(str(HERE/"cut_check.py"))
E=graph["E"]
ADJ=set.union(*graph["faces"](E))-{E}
R=10**12
U=(115457,102333,100000,100000,150472,139973,126860,116290,
   141906,135192,123364,113093)


def check(b,s):
    if not b:
        raise ValueError(s)


def allowed(t,k,x):
    ranges=((-4,0),(0,4),(-1,2))
    a,b=ranges[t]
    return (a<=x[0]<=b and all(-4<=v<=0 for v in x[1:k+1])
            and all(-1<=v<=1 for v in x[k+1:]))


def stabilizer(t,k):
    for p in permutations((1,2,3)):
        if set(p[:k])!=set(range(1,k+1)):
            continue
        for s in product((-1,1),repeat=3-k):
            for flip in range(1+(t==2)):
                yield flip,p,(1,)*k+s


def boundary(sites):
    s=set(sites)
    interior,outside=graph["boundary"](s)
    reach={next(iter(s))}
    while True:
        q=reach|{y for x in reach for y in graph["neighbors"](x) if y in s}
        if q==reach:
            break
        reach=q
    check(len(s)==len(sites) and reach==s and len(interior)+1==len(s),"induced tree")
    check(E in outside,"distinguished edge")
    edges=sorted(outside-{E})
    idx={e:i for i,e in enumerate(edges)}
    rows=[]
    for e in edges:
        near=[]
        for p in graph["faces"](e):
            check(len(outside&p)==2,"pair of crossings")
            near.extend(idx[j] for j in (p-{e}) if j in idx)
        check(len(near)==len(set(near))<=6,"degree")
        rows.append(near)
    check(all(i in rows[j] for i,row in enumerate(rows) for j in row),"symmetry")
    return edges,rows


def majorant(b,rows):
    top=4*max(b)
    x=[top]*len(b)
    for _ in range(110):
        y=[d+(sum(x[j] for j in row)+7)//8 for d,row in zip(b,rows)]
        if x==y:
            break
        x=y
    check(all(8*(x[i]-b[i])>=sum(x[j] for j in row) for i,row in enumerate(rows)),
          "positive diagonal comparison")
    return x


def placement(t,k,item,test=allowed):
    group=list(stabilizer(t,k))
    orbits={}
    def orbit(e):
        if e not in orbits:
            all_edges={graph["move"](e,g) for g in group}
            v=min(all_edges),len(all_edges)
            for y in all_edges:
                orbits[y]=v
        return orbits[e]
    raw=[]
    labels=set()
    force=0
    for alpha,tree in item["trees"]:
        check(type(alpha) is int and alpha>0,"multiplicity")
        check(tree and all(len(v)==4 and all(type(y) is int for y in v)
                           and test(t,k,v) for v in tree),"admissible sites")
        edges,rows=boundary(list(map(tuple,tree)))
        order=[orbit(e)[0] for e in edges]
        labels.update(order)
        raw.append((alpha,order,rows))
        force+=alpha
    check(len(labels)==len(item["dual"]) and all(type(q) is int and q>0 for q in item["dual"]),
          "weight vector")
    dual=dict(zip(sorted(labels),item["dual"]))
    load=Counter()
    for alpha,order,rows in raw:
        b=[dual[s] for s in order]
        for label,amount in zip(order,majorant(b,rows)):
            load[label]+=alpha*amount
    def rate(e):
        cap=Q(8,7) if e in ADJ else Q(1)
        return Q(load[e],R*orbit(e)[1]*dual[e])/cap
    largest=max(rate(e) for e in labels)
    check(largest<=1,"orbit capacity")
    return Q(force,R),dict(kind=[t,k],trees=len(raw),placements=len(group)*len(raw),
                   orbits=len(labels),cut_entries=sum(len(u) for _,u,_ in raw),
                   force=str(Q(force,R)),load_limit=str(largest))


def row_scenarios():
    # Each transverse coordinate is on a wall, one step away, or farther.
    # Orient its nearest wall in the positive direction. Nothing outside
    # the one-plaquette neighborhood is used in this calculation.
    for t,k in product(range(3),range(4)):
        for a in range(4-k):
            walls=([(-20,0),(0,20),(-20,20)][t],)+((-20,0),)*k+((-20,1),)*a+((-20,20),)*(3-k-a)
            def level(x):
                if not all(l<=s<=r for s,(l,r) in zip(x,walls)):
                    return -1
                return sum(s in lr for s,lr in zip(x,walls))
            def kind(e):
                x,y=sorted(map(level,e))
                if x<0:
                    return None if y<0 else y-1
                return (8 if x==y else 4)+x
            check(kind(E)==4*t+k,"root type")
            neighbors=Counter(kind(e) for e in ADJ if kind(e) is not None)
            check(all(0<=i<12 for i in neighbors),"neighbor type")
            yield 4*t+k,neighbors


def proof():
    table=json.loads((HERE/"boundary_trees.json").read_text("ascii"))
    check(table["scale"]==R and len(table["classes"])==12 and len(ADJ)==18,"format")
    values=[]
    facts=[]
    for i,row in enumerate(table["classes"]):
        t,k=divmod(i,4)
        check(row["kind"]==[t,k],"order")
        v,rec=placement(t,k,row)
        values.append(v)
        facts.append(rec)
    count=0
    margins=[Q(5)]*12
    weighted=[Q(5)]*12
    max_cost=Q(0)
    z=Q(13,12)
    for i,w in row_scenarios():
        n=sum(w.values())
        check(n==(12 if i<4 else 18)-i%4,"degree by type")
        cost=Q(sum(U[j]*v for j,v in w.items()),8*U[i])
        max_cost=max(max_cost,cost)
        fixed=1+values[i]-Q(n,56)
        margins[i]=min(margins[i],fixed-cost)
        weighted[i]=min(weighted[i],fixed-cost*(z+1/z)/2)
        count+=1
    check(count==30 and min(margins)>Q(1,100),"gap margin")
    check(min(weighted)>Q(1,400),"weighted margin")
    return dict(status="PASS",trees=sum(v["trees"] for v in facts),
                placements=sum(v["placements"] for v in facts),
                entries=sum(v["cut_entries"] for v in facts),rows=count,
                unweighted_min=str(min(margins)),weighted_min=str(min(weighted)),max_cost=str(max_cost),
                zero_by_type=[float(q) for q in margins],weighted_by_type=[float(q) for q in weighted],
                details=facts)


if __name__=="__main__":
    print(json.dumps(proof(),indent=2))
