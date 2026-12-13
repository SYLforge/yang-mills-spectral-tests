"""Rational checks of open paths and marked cycles on small spin networks.

The direct calculation expands coordinate monomials. It has no path enumeration.
The comparison removes an ordered path or a rooted oriented cycle, then uses
radial moments in the remaining spin integral.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial,prod
import json


def check(c,s):
    if not c:
        raise ArithmeticError(s)


# Quaternion basis, signed labels 0,..,7.
def multiply(x,y):
    i,j=x%4,y%4
    return ((i^j)+4*((x//4)^(y//4)^int(i*j!=0 and j!=1+i%3)))


def inv(x):
    return x^4 if x%4 else x


def twist(u,v):
    return tuple(multiply(multiply(u,j),inv(v)) for j in range(4))


def word_map(j,a):
    return a[j%4]^(4 if j>=4 else 0)


def compose(a,b):
    return tuple(word_map(j,a) for j in b)


def tr(a):
    return sum((1 if v<4 else -1) for j,v in enumerate(a) if v%4==j)


def subs(d,n):
    if d==0:
        if n==0:
            yield ()
    else:
        for h in range(n+1):
            for s in subs(d-1,n-h):
                yield (h,*s)


@lru_cache(None)
def even(a):
    if any(t%2 for t in a):
        return Q(0)
    r=sum(a)//2
    return Q(prod(prod(range(1,j,2)) for j in a),2**r*factorial(r+1))


def coord(n,edges,rot,cap):
    # Convolve powers of the signed monomials x_i O_ij y_j and
    # contract even exponents only at the very end.
    coord_terms=[]
    for h,(a,b) in enumerate(edges):
        for j,v in enumerate(rot[h]):
            coord_terms.append((h,4*a+v%4,4*b+j,1 if v<4 else -1))
    exp=[0]*(4*n)
    deg=[0]*len(edges)
    closed=defaultdict(Q)
    opened=defaultdict(Q)
    nterms=0

    def recurse(start,left,f):
        nonlocal nterms
        nterms+=1
        odd=[j for j,r in enumerate(exp) if r%2]
        if not odd:
            closed[tuple(deg)]+=f*prod(even(tuple(exp[4*i:4*i+4])) for i in range(n))
        elif len(odd)==2 and odd[0]<4 and 4<=odd[1]<8:
            u,v=odd
            exp[u]+=1
            exp[v]+=1
            opened[tuple(deg),u,v-4]+=f*prod(even(tuple(exp[4*i:4*i+4])) for i in range(n))
            exp[u]-=1
            exp[v]-=1
        if not left:
            return
        for k in range(start,len(coord_terms)):
            h,i,j,sign=coord_terms[k]
            v=f
            for a in range(1,left+1):
                deg[h]+=1
                exp[i]+=1
                exp[j]+=1
                v=v*sign/a
                recurse(k+1,left-a,v)
            deg[h]-=left
            exp[i]-=left
            exp[j]-=left
    recurse(0,cap,Q(1))
    return closed,opened,nterms


def extracted(n,edges,labels,cap,closed):
    moves=defaultdict(list)
    for h,((u,v),(x,y)) in enumerate(zip(edges,labels)):
        moves[u].append((v,h,twist(x,y)))
        moves[v].append((u,h,twist(inv(x),inv(y))))
    moments=defaultdict(Q)
    marked=defaultdict(Q)
    statistics=Counter()
    rest=[]
    for d,s in closed.items():
        if not s:
            continue
        counts=Counter()
        for e,t in zip(edges,d):
            for j in e:
                counts[j]+=t
        rest.append((d,s,[counts[i]//2 for i in range(n)]))

    def process(path,use,action,is_open):
        visits=Counter(path if is_open else path[:-1])
        statistics["paths" if is_open else "rooted_loops"]+=1
        if max(visits.values())>=3:
            statistics["multiple"]+=1
        for d,s,t in rest:
            if sum(d)+sum(use)>cap:
                continue
            # D_p times a Beta(2,p) moment. For p=0 the radius is one.
            for j,p in visits.items():
                s*=Q(1,2**p*factorial(p+1))
                s*=Q(factorial(t[j]+1)*factorial(p+1),factorial(p+t[j]+1))
            degree=tuple(a+b for a,b in zip(d,use))
            if is_open:
                for j,x in enumerate(action):
                    moments[degree,x%4,j]+=s*(1 if x<4 else -1)
            else:
                # Mark any closed component, weighted by its length.
                # The 2*k choices of root and orientation leave a factor 1/2.
                marked[degree]+=s*tr(action)/2

    def visit(path,use,act):
        if len(path)>1:
            if path[0]==0 and path[-1]==1:
                process(path,use,act,True)
            if path[0]==path[-1]:
                process(path,use,act,False)
        if len(path)>cap:
            return
        for v,h,m in moves[path[-1]]:
            use[h]+=1
            visit(path+[v],use,compose(act,m))
            use[h]-=1
    for j in range(n):
        visit([j],[0]*len(edges),tuple(range(4)))
    return moments,marked,statistics


def check_graph(n,edges,labels,cap):
    r=[twist(*a) for a in labels]
    closed,opened,total=coord(n,edges,r,cap)
    moments,cycles,counts=extracted(n,edges,labels,cap,closed)
    compared=0
    for size in range(cap+1):
        for d in subs(len(edges),size):
            check(cycles[d]==size*closed[d],"length-marked integral")
            for i,j in product(range(4),repeat=2):
                check(opened[d,i,j]==moments[d,i,j],"open path identity")
            compared+=17
    check(counts["multiple"]>0 and any(opened.values()),"nontrivial cases")
    return dict(vertices=n,edges=len(edges),degree=cap,monomials=total,
                compared=compared,**counts)


def identities():
    count=0
    for x,y in product(range(8),repeat=2):
        r=twist(x,y)
        a=1 if x==0 else -1 if x==4 else 0
        b=1 if y==0 else -1 if y==4 else 0
        check(tr(r)==4*a*b,"closed color trace")
        for z in range(4):
            q=[0]*4
            for i in range(4):
                w=multiply(multiply(r[i],z),inv(i))
                q[w%4]+=1 if w<4 else -1
            desired=[0]*4
            if z==y%4:
                desired[x%4]=4 if x//4==y//4 else -4
            check(q==desired,"rank one map")
            count+=1
    return count


def main():
    cases=[
        check_graph(3,[(0,1),(1,2),(2,0)],[(1,2),(2,1),(3,3)],8),
        check_graph(3,[(0,1),(1,2),(2,0)],[(4,0),(0,0),(0,0)],7),
        check_graph(4,[(0,1),(1,2),(2,3),(3,0),(2,0)],
                    [(1,5),(3,0),(2,1),(1,2),(3,6)],6)]
    print(json.dumps(dict(status="PASS",rank_one=identities(),cases=cases,
                          monomials=sum(x["monomials"] for x in cases),
                          equalities=sum(x["compared"] for x in cases)),indent=2))


if __name__=="__main__":
    main()
