"""Finite checks for the logarithmic-time proof. No Wilson simulation."""
from fractions import Fraction as Q
from itertools import product
from math import prod
import json


def need(test,message):
    if not test:
        raise ArithmeticError(message)


def distance(x,y,M):
    return min((x-y)%M,(y-x)%M)


def forest(M,k):
    """All arrays on a circle, mod simultaneous translations."""
    n=2*k
    ds=[[distance(i,j,M) for j in range(M)] for i in range(M)]
    seen=isolated=ties=0
    bins=[0]*(k+1)
    for a in product(range(M),repeat=n-1):
        seen+=1
        x=(0,*a)
        mst=[min((ds[x[i]][x[j]],j) for j in range(n) if i!=j) for i in range(n)]
        d=[q[0] for q in mst]
        # Drop the edge that closes each cycle. Edges may be parallel.
        parent=list(range(n))
        def root(i):
            while parent[i]!=i:
                i=parent[i]
            return i
        weight=1
        r=0
        for i,(z,j) in enumerate(mst):
            u,v=root(i),root(j)
            if u==v:
                r+=1
            else:
                parent[u]=v
                weight*=1+z
        need(len({root(i) for i in range(n)})==r and r<=k,"forest")
        need(weight<=prod(1+z for z in d),"dropped edge")
        ties+=0 in d
        isolated+=max(d)>=3
        bins[r]+=1
    need(seen==M**(n-1),"count")
    for r in range(k+1):
        need(M**r*(2*k)**(n-r)<=4**k*(M*k)**k,"forest cost")
    return dict(M=M,k=k,tuples=seen,ties=ties,isolated=isolated,roots=bins)


def movers():
    """Check simultaneous shifts of width-three blocks on a longer circle."""
    count=mobile=0
    for M in (32,44,86,113):
        for a,b in product(range(M),repeat=2):
            # Use distinct indices even at the same coordinate.
            x=(0,a,b)
            d=[min(distance(x[i],x[j],M) for j in range(3) if j!=i)
               for i in range(3)]
            u=[s if s>=24 else 0 for s in d]  # radius u/8 at a mobile block
            for i in range(3):
                for j in range(i):
                    if u[i]+u[j]:
                        # Allow one full extra cell per side for a frozen shift.
                        gap=distance(x[i],x[j],M)-5
                        need(gap*8 > u[i]+u[j],"overlap")
            count+=1
            mobile+=sum(q>0 for q in u)
    return dict(tuples=count,mobile_indices=mobile)


def tr(A):
    return A[0][0]+A[1][1]


def mul(A,B):
    return [[sum(A[i][a]*B[a][j] for a in (0,1))
             for j in (0,1)] for i in (0,1)]


def power(A,k):
    if k==0:
        return [[1,0],[0,1]]
    B=power(A,k//2)
    C=mul(B,B)
    return C if k%2==0 else mul(C,A)


def windows():
    n=strict=extra=kernel=0
    for u in (Q(0),Q(1,2),Q(3,4),Q(9,10),Q(1)):
        T=[[1,0],[0,u]]
        for J in ([[1,2],[2,-1]],[[0,1],[1,0]],[[-3,-1],[-1,2]],[[1,0],[0,0]]):
            for k in (2,4,6,8,14):
                for L in (4,8,12):
                    for r in range(0,4*k,4):
                        P=L*k+r
                        need(4*(P//(4*k))==L,"length")
                        Z=tr(power(T,P))
                        left=tr(mul(J,power(T,P-L)))**k
                        right=tr(mul(power(J,k),power(T,r)))*Z**(k-1)
                        need(left<=right,"even window inequality")
                        n+=1
                        strict+=left<right
                        extra+=r!=0
                        kernel+=not u
    J=[[0,1],[-1,0]]
    need(tr(power(J,2))<0,"nonsymmetric control")
    J=[[-2,0],[0,0]]
    need(4*tr(power(J,3))<tr(J)**3,"odd control")
    return dict(cases=n,strict=strict,remainder=extra,kernel=kernel,negative_controls=2)


def sites():
    """A stencil, sixteenth-unit grid, reflection in consecutive cell walls."""
    cloud=[(-2,1,0,3),(13,-3,3,7),(26,2,0,9)]
    count=0
    for M in (12,14):
        for j in (0,1,2):
            offset=next(i for i in range(32) if all((p[j]-i)%32 for p in cloud))
            for delta in product((-1,0,1),repeat=3):
                orig=set()
                for x in (0,4):
                    for sign in (1,-1):
                        for p in cloud:
                            b=tuple((p[l]+32*delta[l]+(x*32 if l==0 else 0))%(M*32)
                                    for l in range(3))+(sign*p[3],)
                            orig.add(b)
                need(len(orig)==12,"stencil")
                for z in range(M):
                    group=[p for p in orig if (p[j]-offset)%(32*M)//32==z]
                    placed=set()
                    for q in range(M):
                        for p in group:
                            a=(p[j]-offset)%32
                            need(0<a<32,"wall")
                            loc=32*q+(a if q%2==0 else 32-a)
                            placed.add((*p[:j],loc,*p[j+1:]))
                    need(len(placed)==M*len(group),"reflected address")
                    count+=bool(group)
    return count


def main():
    rows=[forest(M,k) for M,k in [(4,2),(6,2),(8,2),(12,2),(16,2),
                                    (24,2),(32,2),(6,3),(8,3),(4,4)]]
    print(json.dumps(dict(status="PASS",forests=rows,movers=movers(),
                          windows=windows(),nonempty_cells=sites()),indent=2))


if __name__=="__main__":
    main()
