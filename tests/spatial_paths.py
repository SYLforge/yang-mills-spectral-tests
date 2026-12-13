"""Exact regression tests for paths and holonomies in anisotropic.tex.

The one-dimensional grids are checked in all residues, including a
translated wrap. The quaternion comparisons use directed links on small
periodic cubes with noncommuting entries. No lattice law is sampled.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import json


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def bracket(L,h,j,x):
    # Largest g in G_j below or equal to x, and smallest above or equal.
    n = 1 << (h-j)
    k = ((x+1)*n-1)//L
    low = k*L//n
    return low, low if low == x else (k+1)*L//n


def step(L,h,j,x):
    a,b = bracket(L,h,j,x)
    return a,b,Q(x-a,b-a) if b>a else Q(0)


def grids(limit):
    transitions = histories = seam = 0
    for L in range(4,limit+1):
        h = (L-1).bit_length()
        for x in range(-1,L+1):
            # A pair of paths started in adjacent lifts, in the same order.
            joint = {(x,x+1):Q(1)}
            for j in range(1,h+1):
                transitions += len(joint)
                nxt = defaultdict(Q)
                for (s,t),prob in joint.items():
                    a,b,u = step(L,h,j,s)
                    c,d,v = step(L,h,j,t)
                    check(a<=s<=b and c<=t<=d, "rounding endpoints")
                    for low,high in ((a,b),(c,d)):
                        check(low==high or 1<<(j-1) <= high-low <= 1<<j, "gap")
                        for endpoint in (low,high):
                            check(bracket(L,h,j-1,endpoint)==(endpoint,endpoint), "nesting")
                    levels = sorted({Q(0),u,v,Q(1)})
                    for left,right in zip(levels,levels[1:]):
                        z1 = b if left < u else a
                        z2 = d if left < v else c
                        check(z1 <= z2 and (s!=t or z1==z2), "common uniforms")
                        nxt[z1,z2] += (right-left)*prob
                check(sum(nxt.values())==1, "law")
                check(sum((t-s)*w for (s,t),w in nxt.items())==1, "distance")
                check(sum(w for pair,w in nxt.items() if pair[0]!=pair[1])
                      <= Q(2,1<<j), "meeting")
                for i in range(2):
                    options = set(bracket(L,h,j,x+i))
                    check({pair[i] for pair in nxt} <= options,"support")
                    if j<h:
                        check(len({a%L for a in options})==len(options),"distinct labels")
                    for e in options:
                        check(e+L in bracket(L,h,j,x+i+L),"translation")
                if x == L-1:
                    seam += 1
                joint = dict(nxt)
                histories += 1
            check(all(u%L==v%L==0 for u,v in joint), "root")
    return dict(sides=limit-3, stage_laws=histories, parent_pairs=transitions,
                seam_laws=seam)


I = (1,0,0,0)


def mult(x,y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def star(x):
    return (x[0],-x[1],-x[2],-x[3])


def norm2(x):
    return sum(v*v for v in x)


def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))


def link(x,i,kind):
    # 24 unit Hurwitz quaternions, keeping exact rational coordinates.
    u,v,w = x
    a = (13*u+17*v+19*w+7*i+3*kind+u*w+v*i+u*kind)%24
    if a<8:
        return tuple((-1)**(a%2) if j==a//2 else 0 for j in range(4))
    return tuple(Q(-1 if ((a-8)>>j)&1 else 1,2) for j in range(4))


def shift(x,i,a=1):
    return tuple(v+(a if k==i else 0) for k,v in enumerate(x))


def path(x,y):
    return [(i,1 if y[i]>x[i] else -1) for i in range(3) for _ in range(abs(y[i]-x[i]))]


def walk(L,x,word,kind):
    p = I
    for i,eps in word:
        src = x if eps==1 else shift(x,i,-1)
        a = link(tuple(v%L for v in src),i,kind)
        x = shift(x,i,eps)
        p = mult(p,a if eps==1 else star(a))
    return p


def quat(L):
    h = (L-1).bit_length()
    lines = connectors = different = 0
    for x in product(range(L),repeat=3):
        g = link(x,0,2)
        check(norm2(g)==1,"unit")
        for i in range(3):
            circle = [(i,1)]*L
            a,b = [walk(L,x,circle,k) for k in (0,1)]
            z = g
            for step_number in reversed(range(L)):
                site = tuple(v%L for v in shift(x,i,step_number))
                z = mult(mult(link(site,i,0),z),star(link(site,i,1)))
            check(z==mult(mult(a,g),star(b)),"transport order")
            check((a[0]-b[0])**2 <= norm2(diff(g,z)), "scalar")
            lines += 1
            different += int(mult(a,b)!=mult(b,a))

            if sum(x) % 5:
                continue
            # Two different chains in the lifted grids. Cancel connector
            # factors in a noncommuting product, including the final seam.
            u,v = x,shift(x,i)
            p,q = I,I
            ref = walk(L,u,path(u,v),0)
            stages = I
            for j in range(1,h+1):
                uu = tuple(bracket(L,h,j,c)[(k+j+i)%2] for k,c in enumerate(u))
                vv = tuple(bracket(L,h,j,c)[(1+k+i)%2] for k,c in enumerate(v))
                A = walk(L,u,path(u,uu),0)
                B = walk(L,v,path(v,vv),0)
                D = walk(L,uu,path(uu,vv),0)
                E = walk(L,u,path(u,v),0)
                loop = mult(mult(mult(A,D),star(B)),star(E))
                stages = mult(mult(mult(p,loop),star(p)),stages)
                p,q,u,v = mult(p,A),mult(q,B),uu,vv
                check(mult(mult(p,D),star(q)) == mult(stages,ref), "telescope")
                connectors += 1
            root = I
            for k in range(3):
                check((v[k]-u[k])%L==0,"lift")
                times = (v[k]-u[k])//L
                H = walk(L,(0,0,0),[(k,1)]*L,0)
                for _ in range(abs(times)):
                    root = mult(root,H if times>0 else star(H))
            check(root==D, "winding connector")
    check(different>0, "noncommuting sample")
    return dict(side=L,lines=lines,noncommuting=different,connectors=connectors)


if __name__ == "__main__":
    print(json.dumps(dict(status="PASS",grids=grids(96),
                          products=[quat(n) for n in (4,6,8,10)]),indent=2))
