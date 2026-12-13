"""Exact Dirichlet Green columns, rotations and two conditional-variance identities."""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
import json
import math


def require(ok):
    if not ok:
        raise ArithmeticError("finite cube comparison")


def neighbours(point):
    for j in range(3):
        for step in [-1, 1]:
            q = list(point)
            q[j] += step
            yield tuple(q)


def orbit(point):
    return tuple(sorted(map(abs, point)))


def green(r):
    """Source at the origin. The vertices at max distance r+1 are fixed."""
    if not isinstance(r, int) or not 0 <= r <= 10:
        raise ValueError("use a small nonnegative integer radius")
    rep = list(combinations_with_replacement(range(r+1), 3))
    n = len(rep)
    ind = {x: i for i, x in enumerate(rep)}
    a = [[Q(0)]*(n+1) for i in range(n)]
    a[0][-1] = Q(1)
    for i, x in enumerate(rep):
        a[i][i] = Q(6)
        for y in neighbours(x):
            if orbit(y) in ind:
                a[i][ind[orbit(y)]] -= 1
    for i in range(n):
        pivot = a[i][i]
        require(pivot > 0)
        for j in range(i, n+1):
            a[i][j] /= pivot
        for h in range(n):
            if h != i and a[h][i]:
                b = a[h][i]
                for j in range(i, n+1):
                    a[h][j] -= b*a[i][j]
    u = {x: a[ind[orbit(x)]][-1] for x in product(range(-r, r+1), repeat=3)}
    return u


def mul(u, v):
    a,b,c,d = u
    e,f,g,h = v
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def adj(u):
    a,b,c,d = u
    return (a,-b,-c,-d)


def dot(u, v):
    return sum(a*b for a,b in zip(u, v))


def unit(a, b, c):
    n = 1+a*a+b*b+c*c
    return tuple(Q(z,n) for z in [2-n, 2*a, 2*b, 2*c])


def rotations():
    basis = [unit(*u) for u in [(1,0,0), (0,1,0), (0,0,1)]]
    for i in range(1, 49):
        A,B,L,R,U,V = [unit((i*j+2)%7-3,(i+3*j)%5-2,(i*i+j)%11-5)
                       for j in range(6)]
        c = dot(U, mul(A, mul(V, adj(B))))
        val = 0
        for T in basis:
            X = mul(adj(L), mul(T, L))
            Y = mul(adj(R), mul(T, R))
            val += dot(mul(X, U), mul(A, mul(mul(Y, V), adj(B))))
        short = 4*mul(mul(L,A),adj(R))[0]*dot(mul(L,U),mul(R,mul(V,adj(B))))-c
        require(val == short)
    return 48


def identities(h):
    j = 0
    for beta, m, k in product([Q(1), Q(7,2), Q(64), Q(1024)],
                              [Q(0), Q(5,9), Q(1)], [Q(0), h, Q(2,7)]):
        a = beta*(1-m)/3
        b = a-2*h*m+k-3*h*h*m/beta
        require((b+2*h+3*h*h/beta-k) == (1+3*h/beta)**2*a)
        require(a-h*m+h == (1+3*h/beta)*a)
        j += 1
    return j


def main():
    rows = []
    prev = 0
    for r in range(7):
        u = green(r)
        h = u[0,0,0]
        require(h > prev)
        prev = h
        energy = Q(0)
        for x, val in u.items():
            require(val > 0)
            lap = 0
            for y in neighbours(x):
                diff = val-u.get(y, 0)
                lap += diff
                energy += diff**2/(2 if y in u else 1)
            require(lap == int(not any(x)))
        require(energy == h)
        # Independent sine diagonalization on the full cube.
        d = 2*r+2
        spec = math.fsum((2/d)**3/sum(4*math.sin(k*math.pi/(2*d))**2 for k in ks)
                         for ks in product(range(1,d,2),repeat=3))
        require(abs(spec-float(h)) < 2e-15)
        rows.append([r,len(u),str(h),float(h),identities(h)])
    print(json.dumps({"status":"PASS","quaternion_comparisons":rotations(),
                      "columns":["radius","sites","g_exact","g","identity_pairs"],
                      "rows":rows},indent=2))


if __name__ == "__main__":
    main()
