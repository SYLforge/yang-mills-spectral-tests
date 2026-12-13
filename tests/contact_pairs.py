"""Test the two projections with exact finite conditional expectations.

This is a one-dimensional spin measure and noncommuting quaternion words.
It tests the projection proof, not any estimate for the Wilson integral.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json


def require(ok):
    if not ok:
        raise ArithmeticError("projection identity")


def mul(a,b):
    w,x,y,z = a
    t,i,j,k = b
    return (w*t-x*i-y*j-z*k, w*i+x*t+y*k-z*j,
            w*j-x*k+y*t+z*i, w*k+x*j-y*i+z*t)


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


n = 10
states = list(product((-1,1),repeat=n))


def word(s, sites):
    q = (1,0,0,0)
    for l in sites:
        v = [0]*3
        v[l%3] = 4*s[l]
        q = mul(q,(3,*v))
    # The omitted common factor for a four-letter word is 5**(-4).
    require(dot(q,q)==25**len(sites))
    return q


def weight(s):
    w = 1
    for i,v in enumerate(s):
        w *= 4+(i%3-1)*v+2*v*s[i-1]
    require(w>0)
    return w


def gap(a,b):
    return min((a-b)%n,(b-a)%n)


weights = [weight(s) for s in states]


@lru_cache(None)
def observations(i):
    sites = tuple((i+j)%n for j in (0,2,4,6))
    return sites,[word(s,sites) for s in states]


@lru_cache(None)
def freeze(i,free):
    sites,rows = observations(i)
    require(free <= set(sites))
    def key(s):
        return tuple(x for l,x in enumerate(s) if l not in free)
    totals = defaultdict(lambda: [0,0,0,0,0])
    for w,s,y in zip(weights,states,rows):
        a = totals[key(s)]
        for l,x in enumerate((*y,1)):
            a[l] += w*x
    vals = {k:tuple(F(z,w) for z in xyz) for k,(*xyz,w) in totals.items()}
    return [vals[key(s)] for s in states]


def cross(x,y):
    return sum(w*dot(a,b) for a,b,w in zip(x,y,weights))


def diff(x,y):
    return list(map(minus,x,y))


def run():
    counts = [0,0,0,0]
    energy,upper = F(0),F(0)
    for i,j in product(range(n),repeat=2):
        a,x = observations(i)
        b,y = observations(j)
        # Different free sets let both kinds of residual occur.
        A,B = frozenset(a[:3]),frozenset(b[:3])
        p,q = freeze(i,A),freeze(j,B)
        left,right = diff(x,p),diff(y,q)
        expected = cross(left,right)
        for radius in (1,0):
            aa = frozenset(k for k in A if min(gap(k,t) for t in b)>radius)
            bb = frozenset(k for k in B if min(gap(k,t) for t in a)>radius)
            u,v = freeze(i,aa),freeze(j,bb)
            l,r = diff(u,p),diff(v,q)
            actual = cross(l,r)
            if radius == 0:
                # The negative control wrongly ignores adjacent interactions.
                counts[3] += int(actual!=expected)
                continue
            require(cross(diff(x,u),right)==0 and cross(l,diff(y,v))==0)
            require(actual==expected)
            L,R = cross(l,l),cross(r,r)
            require(L==cross(u,u)-cross(p,p) and R==cross(v,v)-cross(q,q))
            require(2*actual<=L+R)
            energy += expected
            upper += (L+R)/2
            counts[0] += 1
            counts[1] += int(actual!=0)
            counts[2] += int(0<len(aa)<len(A))
    norm = sum(weights)*n**2*25**4
    require(0 < energy < upper and min(counts)>0)
    return dict(status="PASS",states=len(states),ordered_pairs=counts[0],
                nonzero=counts[1],partial_retention=counts[2],
                wrong_radius_failures=counts[3],square=str(energy/norm),
                upper=str(upper/norm),ratio=float(energy/upper))


if __name__=="__main__":
    print(json.dumps(run(),indent=2))
