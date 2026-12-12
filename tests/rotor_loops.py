"""Finite Wilson-loop algebra for the SU(2) spatial Hamiltonian.

A nonempty word lists its tail vertices in order. The last vertex joins the
first. A term is a product of normalized real traces. The empty term is 1.
All coefficients and all reported majorants are exact rationals. No spin cutoff.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json


def need(x,what):
    if not x:
        raise ArithmeticError(what)


def rot(w,i):
    return w[i:]+w[:i]


def invert(w):
    return w[:1]+w[:0:-1]


def canonical(w):
    """Cyclic backtracking, conjugation and reversal."""
    if not w:
        return ()
    stack=[]
    for v in w+w[:1]:
        if len(stack)>=2 and v==stack[-2]:
            stack.pop()
        else:
            stack.append(v)
    need(stack[0]==stack[-1],"open word")
    stack.pop()
    while len(stack)>=2 and stack[1]==stack[-1]:
        stack=stack[1:-1]
    if not stack:
        return ()
    w=tuple(stack)
    need(len(w)>=4,"short word")
    base=min(w)
    return min(q for i,v in enumerate(w) if v==base for q in (rot(w,i),invert(rot(w,i))))


def term(words):
    return tuple(sorted(v for v in map(canonical,words) if v))


def length(t):
    return sum(map(len,t))


def occurrences(t):
    for l,w in enumerate(t):
        for i,a in enumerate(w):
            b=w[(i+1)%len(w)]
            yield l,i,a,b


def replace(t,omit,*words):
    return term([w for j,w in enumerate(t) if j not in omit]+list(words))


def laplace(t):
    """Return the diagonal and strict remainder of sum_i Delta_i."""
    incidence=defaultdict(list)
    for l,i,a,b in occurrences(t):
        incidence[(min(a,b),max(a,b))].append((l,i))
    diagonal=-3*length(t)
    lower=defaultdict(int)
    for hits in incidence.values():
        for (l,i),(n,j) in combinations(hits,2):
            a=rot(t[l],i)
            if l==n:
                d=j-i
                diagonal-=2
                if a[0]==a[d]:
                    need(a[1]==a[d+1],"same traversal")
                    # Two occurrences in one word with the same orientation.
                    lower[replace(t,{l},a[:d]+invert(a[d:]))]-=4
                else:
                    need(a[1]==a[d] and a[0]==a[(d+1)%len(a)],"inverse traversal")
                    lower[replace(t,{l},a[1:d],a[d+1:])]+=8
            else:
                b=rot(t[n],j)
                if a[0]!=b[0]:
                    b=invert(rot(b,1))
                need(a[:2]==b[:2],"common link")
                lower[replace(t,{l,n},a+invert(b))]+=1
                lower[replace(t,{l,n},a+b)]-=1
    for child in lower:
        need((length(child),len(child))<(length(t),len(t)),"triangularity")
    return diagonal,dict(lower)


@lru_cache(maxsize=50000)
def green(t):
    """Solve -Delta G(t)=t modulo constants."""
    if not t:
        return ()
    diagonal,lower=laplace(t)
    vals=defaultdict(Q)
    vals[t]=Q(1,-diagonal)
    for child,z in lower.items():
        for u,a in green(child):
            vals[u]+=Q(z,-diagonal)*a
    return tuple((u,a) for u,a in vals.items() if a)


def root_cycle(t,k):
    return tuple(tuple(rot(v,k) for v in w) for w in t)


def translated(t,offset):
    a,b,c=offset
    return tuple(tuple((x+a,y+b,z+c) for x,y,z in w) for w in t)


def align(A,B):
    """All matching pairs of occurrences in a rooted term and any copy of B.

    Each match accounts for exactly one orientation and one translation of
    the second root. The output is the cross derivative dot product.
    """
    for k in range(3):
        T=root_cycle(B,k)
        for i,r,x,y in occurrences(A):
            a=rot(A[i],r)
            for j,s,u,v in occurrences(T):
                same=all(h-g==m-n for h,g,m,n in zip(x,y,u,v))
                rev=all(h-g==m-n for h,g,m,n in zip(x,y,v,u))
                if not (same or rev):
                    continue
                shift=tuple(t-z for t,z in zip(x,u if same else v))
                Q0=translated(T,shift)
                b=rot(Q0[j],s)
                if rev:
                    b=invert(rot(b,1))
                need(a[:2]==b[:2],"align")
                old=A[:i]+A[i+1:]+Q0[:j]+Q0[j+1:]
                yield term(old+(a+invert(b),)),term(old+(a+b,))


def build(maxorder):
    # Each translate and the other two cyclic spatial orientations of this
    # first plaquette are implicit. Weights are nonnegative majorants.
    loop=term([((0,0,0),(1,0,0),(1,1,0),(0,1,0))])
    out={1:{loop:Q(1,12)}}
    for n in range(2,maxorder+1):
        row=defaultdict(Q)
        for i in range(1,n//2+1):
            j=n-i
            mult=1 if i==j else 2
            for a,ca in out[i].items():
                for b,cb in out[j].items():
                    factor=mult*ca*cb/2
                    for short,long in align(a,b):
                        for t in (short,long):
                            for child,v in green(t):
                                row[child]+=factor*abs(v)
        out[n]=dict(row)
    return out


def sizes(terms):
    row=defaultdict(Q)
    for t,c in terms.items():
        row[length(t)]+=length(t)*abs(c)
    return dict(row)


def report(order=3):
    out=build(order)
    stats={}
    for i,terms in out.items():
        w=sizes(terms)
        stats[i]=dict(terms=len(terms),links={n:str(q) for n,q in sorted(w.items())},
                      moments=[str(sum(q*n**j for n,q in w.items())) for j in range(3)])
    return stats


if __name__=="__main__":
    print(json.dumps(report(),indent=2))
