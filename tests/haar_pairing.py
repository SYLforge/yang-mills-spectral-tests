"""Small exact tests of the SU(2) Haar pairing and circuit factors.

Two vertices joined by several independently labelled links. All arithmetic
is rational, including the test quaternions and the integrated characters.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product,permutations
from math import factorial,prod
import json


def need(test,label):
    if not test:
        raise ArithmeticError(label)


B=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
I,J,K,L=B
SITES=[
    (I,I,I,I),
    (I,J,K,L),
    (K,I,J,J),
    (L,K,L,I),
    (tuple(Q(i,2) for i in (1,1,-1,1)), I,J,K),
    (L,tuple(Q(i,5) for i in (3,0,4,0)),I,K),
]
ZERO=(0,)*8


def star(q):
    return (q[0],-q[1],-q[2],-q[3])


def mul(q,z):
    a,b,c,d=q
    w,x,y,f=z
    return (a*w-b*x-c*y-d*f,a*x+b*w+c*f-d*y,
            a*y+c*w+d*x-b*f,a*f+d*w+b*y-c*x)


@lru_cache(None)
def link(x,y):
    # fundamental trace of x^{-1} g_0 y g_1^{-1} in two unit quaternions
    p={}
    for i,u in enumerate(B):
        z=mul(mul(star(x),u),y)
        for j,c in enumerate(z):
            if c:
                p[B[i]+B[j]]=2*c
    return p


@lru_cache(None)
def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def times(a,b):
    p=defaultdict(int)
    for i,v in a.items():
        for j,w in b.items():
            p[plus(i,j)]+=v*w
    return {i:v for i,v in p.items() if v}


@lru_cache(None)
def character(n,u,v):
    if n==0:
        return {ZERO:1}
    if n==1:
        return link(u,v)
    p=times(link(u,v),character(n-1,u,v))
    for i,w in character(n-2,u,v).items():
        p[i]=p.get(i,0)-w
    return p


@lru_cache(None)
def moment(p):
    if any(i%2 for i in p):
        return 0
    return Q(prod(prod(range(1,i,2)) for i in p),prod(range(4,4+sum(p),2)))


def integrate(n,x,y):
    p={ZERO:1}
    for degree,u,v in zip(n,x,y):
        p=times(p,character(degree,u,v))
    return sum(w*moment(key[:4])*moment(key[4:]) for key,w in p.items())


def pairings(left,labels):
    if not left:
        yield ()
        return
    i=left[0]
    for j in left[1:]:
        if labels[i]==labels[j]:
            continue
        rest=tuple(t for t in left[1:] if t!=j)
        for a in pairings(rest,labels):
            yield ((i,j),)+a


def contraction(p,q,labels):
    # Alternate between the right and left endpoint pairings. Inverting
    # a strand reverses its matrix. Epsilon order determines the sign.
    def swaps(a):
        return {i:j for x,y in a for i,j in ((x,y),(y,x))}
    left,right=swaps(p),swaps(q)
    remaining=set(range(len(labels)))
    sign=1
    out=[]
    while remaining:
        start=i=min(remaining)
        word=[]
        while True:
            j=right[i]
            k=left[j]
            sign*=(-1 if (i<j)==(j<k) else 1)
            word.extend((labels[i],labels[j]))
            remaining.remove(i)
            remaining.remove(j)
            if k==start:
                break
            i=k
        out.append(tuple(word))
    return tuple(sign*prod(trace(w,x) for w in out) for x in SITES)


@lru_cache(None)
def trace(word,x):
    v=I
    for i,j in enumerate(word):
        v=mul(v,star(x[j]) if i%2 else x[j])
    return 2*v[0]


def circuits(n):
    # The two starting vertices cancel the orientation factor two.
    # The coefficient from a cyclically based word of length l is 1/l.
    r=len(n)
    values=defaultdict(lambda:[Q(0)]*len(PAIRS))
    for length in range(2,sum(n)+1,2):
        for w in product(range(r),repeat=length):
            if any(y==z for y,z in zip(w,w[1:]+w[:1])):
                continue
            use=tuple(w.count(i) for i in range(r))
            if any(y>z for y,z in zip(use,n)):
                continue
            f=[trace(w,x) for x in SITES]
            for a,(i,j) in enumerate(PAIRS):
                values[use][a]+=Q(f[i]*f[j],length)
    @lru_cache(None)
    def exponential(target):
        # Euler derivative of the exponential in the bundle variables.
        if not sum(target):
            return [Q(1)]*len(PAIRS)
        y=[Q(0)]*len(PAIRS)
        for c,z in values.items():
            rest=tuple(i-j for i,j in zip(target,c))
            if min(rest)<0:
                continue
            for a,v in enumerate(exponential(rest)):
                y[a]+=z[a]*v*Q(sum(c),sum(target))
        return y
    return exponential(n)


def psd(values):
    m=len(SITES)
    a=[[Q(0)]*m for _ in SITES]
    for (i,j),x in zip(PAIRS,values):
        a[i][j]=a[j][i]=x
    for i in range(m):
        need(a[i][i]>=0,"negative pivot")
        if a[i][i]==0:
            need(all(a[i][j]==0 for j in range(i+1,m)),"unmatched null vector")
        else:
            for j,k in product(range(i+1,m),repeat=2):
                a[j][k]-=a[j][i]*a[i][k]/a[i][i]


PAIRS=[(i,j) for i in range(len(SITES)) for j in range(i+1)]


def check(n):
    labels=tuple(i for i,t in enumerate(n) for _ in range(t))
    match=list(pairings(tuple(range(sum(n))),labels))
    perm=[tuple(t for part in a for t in part)
          for a in product(*(permutations([j for j,y in enumerate(labels) if y==i])
                             for i in range(len(n))))]
    need(len(perm)==prod(factorial(i) for i in n),"edge factorial")
    table={(p,q):contraction(p,q,labels) for p in match for q in match}
    vals=[]
    for p,q in table:
        cols=[table[p,tuple(sorted((s[i],s[j]) for i,j in q))] for s in perm]
        vals.append([Q(sum(c),len(cols)) for c in zip(*cols)])
    scale=factorial(sum(n)//2+1)**2
    words=circuits(n)
    exact=[]
    extra=[]
    for a,(i,j) in enumerate(PAIRS):
        haar=integrate(n,SITES[i],SITES[j])
        need(haar==sum(x[i]*x[j] for x in vals)/scale,"Haar pairing")
        z=sum(x[i]*x[j] for x in table.values())
        need(words[a]==Q(z,len(perm)),"circuit coefficient")
        exact.append(haar)
        extra.append(Q(z,scale)-haar)
    psd(exact)
    psd(extra)
    return {"labels":n,"pairings":len(match),
            "trace_difference":str(sum(x for x,(i,j) in zip(extra,PAIRS) if i==j))}


def main():
    need(all(mul(q,star(q))==I for s in SITES for q in s),"unit sphere")
    cases=[(1,1),(2,2),(1,1,2),(1,1,1,1),(2,2,2),(1,1,2,2),(1,1,1,3),(3,3)]
    out=[check(n) for n in cases]
    need(any(Q(row["trace_difference"])>0 for row in out),"strict Jensen example")
    print(json.dumps(dict(status="PASS",independent_integrals=len(cases)*len(PAIRS),
                          examples=out),indent=2))


if __name__=="__main__":
    main()
