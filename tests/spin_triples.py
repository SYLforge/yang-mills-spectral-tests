"""Exact tests of the angular inequality in the spin response paper.

The first computation contracts powers of an inner product by the zonal
recurrence. The second uses direct monomials at one pinned spin. It
does not condition on the one-dimensional variables in the proof.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, prod
import json


def require(ok):
    if not ok:
        raise ArithmeticError("triple moments")


def check(N):
    # Expansion of t^j in normalized zonal polynomials. The multiplicity
    # of degree l is h_l and the triple integral of equal degrees is h_l^-2.
    powers = [[Q(1)]]
    for j in range(22):
        line = [Q(0)]*(j+2)
        for k,v in enumerate(powers[-1]):
            r = Q(k,2*k+N-2) if k else Q(0)
            if k:
                line[k-1] += r*v
            line[k+1] += (1-r)*v
        powers.append(line)

    def multiplicity(k):
        return ((2*k+N-2)*factorial(k+N-3)//(factorial(N-2)*factorial(k))
                if k else 1)

    def tri(a,b,c):
        return sum(powers[a][k]*powers[b][k]*powers[c][k]/multiplicity(k)**2
                   for k in range(min(a,b,c)+1))

    @lru_cache(None)
    def moment(alpha):
        if any(v%2 for v in alpha):
            return Q(0)
        return Q(prod(prod(range(1,v,2)) for v in alpha),
                 prod(range(N,N+sum(alpha),2)))

    def split(t, n):
        if n==1:
            yield (t,)
        else:
            for i in range(t+1):
                for v in split(t-i,n-1):
                    yield (i,)+v

    def direct(a,b,c):
        x = Q(0)
        for v in split(c,N):
            m = factorial(c)//prod(map(factorial,v))
            x += m*moment((a+v[0],)+v[1:])*moment((b+v[0],)+v[1:])
        return x

    signs = monomials = 0
    for i in range(21):
        for j in range(21):
            for k in range(21):
                if i+j+k <= 9:
                    require(tri(i,j,k) == direct(i,j,k))
                    monomials += 1
                if (i-j)%2 or (i-k)%2:
                    continue
                normal = tri(i,j,k)
                mixed = (tri(i+1,j+1,k+1) - (tri(i+2,j,k)+tri(i,j+2,k))/N
                         + normal/(N*N))
                cov = tri(i+2,j+2,k)*normal-tri(i+2,j,k)*tri(i,j+2,k)
                require(normal > 0 and mixed >= 0 and cov >= 0)
                signs += 1
    return dict(N=N,monomial_comparisons=monomials,nontrivial_triples=signs)


if __name__ == "__main__":
    print(json.dumps(dict(status="PASS",cases=[check(N) for N in (2,3,4,10)]),indent=2))
