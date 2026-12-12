"""Integer and rational verification of all gauge-cut templates, stdlib only.

The certificate stores the sites of each induced tree in Z^4 and an arbitrary
positive integer vector in lexicographic order of its external (undirected)
links, excluding the distinguished link. Neither an optimizer nor a saved
graph is trusted. The proof in the gauge-cuts paper explains the weights.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path


ROOT=(0,0,0,0)
END=(1,0,0,0)
E=(ROOT,END)
DIRECTIONS=tuple(product(range(4),(-1,1)))
ISOMETRIES=tuple(product((False,True),permutations([1,2,3]),product((-1,1),repeat=3)))
C=Q(507,4000)
ETA=1/(1-C)
R=10**12


def need(b,what):
    if not b:
        raise ArithmeticError(what)


def vec(x,k,d):
    y=list(x)
    y[k]+=d
    return tuple(y)


def edge(x,y):
    return (x,y) if x<y else (y,x)


def neighbors(x):
    return {vec(x,i,d) for i,d in DIRECTIONS}


def boundary(sites):
    outside=set()
    interior=set()
    for x in sites:
        for y in neighbors(x):
            if y in sites:
                interior.add(edge(x,y))
            else:
                outside.add(edge(x,y))
    return interior,outside


def faces(e):
    x,y=e
    for k,d in DIRECTIONS:
        if x[k]==y[k]:
            a,b=vec(x,k,d),vec(y,k,d)
            yield {e,edge(y,b),edge(a,b),edge(x,a)}


def move(e,g):
    flip,per,sign=g
    def action(x):
        return ((1-x[0] if flip else x[0]),)+tuple(x[i]*d for i,d in zip(per,sign))
    return edge(*map(action,e))


@lru_cache(None)
def orbit(e):
    return tuple(move(e,g) for g in ISOMETRIES)


def load_graph(record):
    s={tuple(row) for row in record["sites"]}
    need(all(len(x)==4 and all(type(y)==int for y in x) for x in s),"integer coordinates")
    need(ROOT in s and END not in s and len(s)==len(record["sites"]),"separation")
    reach={ROOT}
    while True:
        plus=reach|{y for x in reach for y in neighbors(x) if y in s}
        if plus==reach:
            break
        reach=plus
    interior,outer=boundary(s)
    need(reach==s and len(interior)==len(s)-1,"induced tree")
    need(E in outer,"crossing")
    cut=sorted(outer-{E})
    index={e:i for i,e in enumerate(cut)}
    graph=[]
    for e in cut:
        adjacent=[]
        for face in faces(e):
            need(len(face & outer)==2,"exactly two boundary edges in a crossing square")
            adjacent.extend(index[f] for f in (face-{e}) if f in index)
        need(len(set(adjacent))==len(adjacent)<=6,"simple cut graph")
        graph.append(adjacent)
    need(all(i in graph[j] for i,row in enumerate(graph) for j in row),"undirected graph")
    return cut,graph


def temporal_cost(z):
    # z=exp(m/2), t measured at the link midpoint.
    return z*z+1/(z*z)-2 + 2*(z+1/z-2)


def prove():
    data=json.loads(Path(__file__).with_name("cut_templates.json").read_text("utf8"))
    need(data["scale"]==R and len(ISOMETRIES)==96,"certificate format")
    touched=set.union(*faces(E))-{E}
    need(len(touched)==18,"plaquette neighbors")
    load=Counter()
    total=0
    size=0
    mins=[100]*4
    maxs=[-100]*4
    rows=[]
    for rec in data["templates"]:
        alpha=rec["alpha"]
        u=rec["vec"]
        cut,graph=load_graph(rec)
        need(type(alpha)==int and alpha>0 and len(u)==len(cut),"shape input")
        need(all(type(z)==int and z>0 for z in u),"strictly positive vector")
        total+=alpha
        size+=len(cut)
        rows.append((len(rec["sites"]),len(cut)))
        for i,(e,adj) in enumerate(zip(cut,graph)):
            # w_i = u_i / ((I-C Adj) u)_i. Round w_i upwards on a 1/R grid.
            den=C.denominator*u[i]-C.numerator*sum(u[j] for j in adj)
            need(den>0,"positive diagonal comparison")
            wi=-(-R*C.denominator*u[i]//den)
            need(wi*den >= R*C.denominator*u[i],"outward rounding")
            for a in orbit(e):
                load[a]+=alpha*wi
                for x in a:
                    for k,t in enumerate(x):
                        mins[k]=min(mins[k],t)
                        maxs[k]=max(maxs[k],t)
    need(E not in load and touched<=load.keys(),"exclusion and active coverage")
    span=max(b-a for a,b in zip(mins,maxs))
    need(span<=8,"rectangular tori of lengths at least ten")
    def usage(active):
        return max(Q(v,R**2*len(ISOMETRIES)) for e,v in load.items() if (e in touched)==active)
    l1,l0=usage(True),usage(False)
    need(l1<=ETA and l0<=1,"capacity exceeded")
    forced=Q(total,R)
    k0=1+forced-18*C/(1-C)
    z=Q(31,30)
    km=k0-C*temporal_cost(z)
    need(forced>Q(161376,100000) and km>Q(1,4000),"weighted margin")
    return dict(status="PASS",coupling_ceiling="64/125",angle_ceiling=str(C),
                templates=len(rows),cut_sites_and_links=rows,integer_entries=size,
                orbit_placements=len(rows)*len(ISOMETRIES),capacity_slots=len(load),
                ranges=[mins,maxs],active_utilization=str(l1/ETA),other_utilization=str(l0),
                forced_sum=str(forced),unweighted_margin=str(k0),
                exp_half_rate=str(z),weighted_margin=str(km),
                margin_lower="1/4000",sense="finite arithmetic, see analytic hypotheses")


if __name__=="__main__":
    print(json.dumps(prove(),indent=2))
