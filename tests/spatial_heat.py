"""Check connection algebra and closed-walk heat traces with exact integers."""
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import json

path = run_path(str(Path(__file__).with_name("spatial_paths.py")))
mult,star,link,check,shift = [path[k] for k in ("mult","star","link","check","shift")]
BASIS = [tuple(int(i==j) for i in range(4)) for j in range(4)]
GROUP = BASIS+[tuple(-u for u in p) for p in BASIS]+list(product((-Q(1,2),Q(1,2)),repeat=4))


def rotation(a,b):
    cols = [mult(mult(a,e),star(b)) for e in BASIS]
    check(sum(c[i] for i,c in enumerate(cols)) == 4*a[0]*b[0], "real trace")
    for i,c in enumerate(cols):
        for j,d in enumerate(cols):
            check(sum(x*y for x,y in zip(c,d))==int(i==j), "orthogonal")
    return list(zip(*cols))


def trace_test(L,degree):
    sites = list(product(range(L),repeat=3))
    vertex = {x:j for j,x in enumerate(sites)}
    rows = [[] for _ in range(4*len(sites))]
    simple = [[] for _ in sites]
    for x in sites:
        for k in range(3):
            y = tuple(v%L for v in shift(x,k))
            i,j = vertex[x],vertex[y]
            simple[i].append(j)
            simple[j].append(i)
            R = rotation(link(x,k,0),link(x,k,1))
            for a,b in product(range(4),repeat=2):
                r = R[a][b]*2
                check(int(r)==r,"scale")
                if r:
                    rows[4*i+a].append((4*j+b,int(r)))
                    rows[4*j+b].append((4*i+a,int(r)))
    # The return count of the scalar graph is translation invariant.
    scalar = [1]+[0]*(len(sites)-1)
    exact = [0]*(degree+1)
    upper = [0]*(degree+1)
    for power in range(degree+1):
        upper[power] = 4*len(sites)*scalar[0]*2**power
        scalar = [sum(scalar[j] for j in nb) for nb in simple]

    for i in range(len(rows)):
        v = [0]*len(rows)
        v[i] = 1
        for m in range(degree+1):
            exact[m] += v[i]
            if m < degree:
                v = [sum(c*v[k] for k,c in row) for row in rows]
    check(all(abs(x)<=u for x,u in zip(exact,upper)),"closed walks")
    check(exact[2]==upper[2] and exact[4]<upper[4],"strict comparison")
    return dict(L=L, order=len(rows), scaled_traces=exact, scaled_bounds=upper)


def scalar_test():
    tests=0
    for s in range(2,33):
        for i,j in product(range(9),repeat=2):
            x,y = i*i,j*j
            check(4*(s-1)*(i**s-j**s)**2 <= s*s*(x-y)*(x**(s-1)-y**(s-1)),
                  "time power")
            tests+=1
    return tests


if __name__ == "__main__":
    for a,b in product(GROUP,repeat=2):
        rotation(a,b)
    print(json.dumps(dict(status="PASS",rotations=len(GROUP)**2,power_checks=scalar_test(),
                          connections=[trace_test(4,12),trace_test(6,10)]),indent=2))
