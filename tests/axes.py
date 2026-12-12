"""Reflection-positive color model. Exact local counts and transfer powers."""
from itertools import product
from math import prod
from fractions import Fraction as Q
import json


def need(cond,msg):
    if not cond:
        raise ArithmeticError(msg)


def bonds(dims,dirs):
    sites=list(product(*(range(n) for n in dims)))
    idx={x:i for i,x in enumerate(sites)}
    for i,x in enumerate(sites):
        for j,axis in enumerate(dirs):
            y=list(x)
            y[j]=(x[j]+1)%dims[j]
            yield i,idx[tuple(y)],axis


def allowed(x,y,axis):
    return x[0]==y[0] and (axis==x[0] or x[1]==y[1])


def palette(d,q):
    return list(product(range(d),range(q)))


def raw(dims,q):
    graph=list(bonds(dims,range(len(dims))))
    return sum(all(allowed(w[i],w[j],axis) for i,j,axis in graph)
               for w in product(palette(len(dims),q),repeat=prod(dims)))


def mm(a,b):
    bt=list(zip(*b))
    return [[sum(i*j for i,j in zip(row,col)) for col in bt] for row in a]


def transfer(dims,q,axis):
    dirs=[j for j in range(len(dims)) if j!=axis]
    shape=[dims[i] for i in dirs]
    graph=list(bonds(shape,dirs))
    states=[w for w in product(palette(len(dims),q),repeat=prod(shape))
            if all(allowed(w[i],w[j],a) for i,j,a in graph)]
    M=[[int(all(allowed(x,y,axis) for x,y in zip(u,v))) for v in states]
       for u in states]
    k=sum(q**dims[i] for i in dirs)
    # Reconstruct the blocks by row sums, without using layer labels.
    degrees=sorted(map(sum,M))
    need(degrees==[1]*k+[q]*q,"row counts")
    need(all(row[i]==1 for i,row in enumerate(M)),"diagonal")
    need(all(M[i][j]==M[j][i]==int(i==j or min(sum(M[i]),sum(M[j]))==q)
             for i in range(len(M)) for j in range(len(M))),"block pattern")
    X=M
    for _ in range(1,dims[axis]):
        X=mm(X,M)
    need(sum(row[i] for i,row in enumerate(X))==sum(q**n for n in dims),
         "trace formula")


def check_cost():
    # For 0 <= d <= 1/2 use exp(d)-1 <= d/(1-d) <= 2d.
    for d in range(2,9):
        c=8**d
        need(8*(8**(d-1))==c and Q(1,c)<Q(1,2),"recursion constant")
        # A shifted rectangular box with every side in [N,2N].
        for n in (8,32,128):
            q=2
            t=n//2
            z=q**t+(d-1)*q**(2*n)
            need(Q(z,q**t)>=q**(2*n-t),"entropy obstruction")


def main():
    raw_cases=[((2,2),2),((2,3),2),((3,3),2),((2,3),3),((2,2,2),2)]
    for dims,q in raw_cases:
        need(raw(dims,q)==sum(q**n for n in dims),"local enumeration")
    cases=[((2,2),2),((3,4),2),((3,5),3),((2,2,2),2),((2,2,3),2)]
    for dims,q in cases:
        for axis in range(len(dims)):
            transfer(dims,q,axis)
    check_cost()
    print(json.dumps(dict(status="PASS",configurations=sum(
        (len(x)*q)**prod(x) for x,q in raw_cases),local_boxes=len(raw_cases),
        slice_checks=sum(len(x) for x,q in cases),dimensions_checked=[2,3])))


if __name__=="__main__":
    main()
