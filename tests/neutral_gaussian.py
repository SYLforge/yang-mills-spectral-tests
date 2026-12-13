"""Check the Gaussian transfer inequalities on finite SU(2) inputs.

Work in 16 real coordinates. Expand a squared average of two quaternion
product projections to all orders at each point. Taylor coefficients and
their contractions are exact rationals. Only exponentials, square roots
and the residual positive-definiteness test use Arb intervals.
"""
from collections import Counter
from fractions import Fraction as Q
from math import factorial,prod
import json
from flint import arb,ctx


def check(b):
    if not b:
        raise ArithmeticError("uncertified Gaussian comparison")


def real(x):
    return arb(x.numerator)/x.denominator


def point(seed):
    # Rational stereographic coordinates on S^3.
    a = [(seed*seed+3*seed+1)%13-6,(seed**3+5*seed+7)%17-8,
         (seed**2+4*seed+1)%19-9]
    z = sum(k*k for k in a)
    out = tuple(Q(t,100+z) for t in (100-z,*(20*k for k in a)))
    check(sum(t*t for t in out)==1)
    return out


def product_rule(i,j):
    if not i or not j:
        return 1,i+j
    if i==j:
        return -1,0
    return (1 if j==i%3+1 else -1),6-i-j


def multiply(a,b):
    out=Counter()
    for u,x in a.items():
        for v,y in b.items():
            out[tuple(sorted(u+v))] += x*y
    return out


def polynomial(values):
    x=[{():v,(i,):Q(1)} for i,v in enumerate(values)]
    vec=[Counter() for _ in range(4)]
    for start in (0,8):
        for i in range(4):
            for j in range(4):
                sign,k=product_rule(i,j)
                for term,weight in multiply(x[start+i],x[start+4+j]).items():
                    vec[k][term] += sign*weight/2
    res=Counter()
    for v in vec[1:]:
        res.update(multiply(v,v))
    check(0 <= res[()] <= 1)
    check(max(map(len,res))==4)
    return dict(res)


def contraction(a,b):
    # A Taylor coefficient is the derivative divided by the multi-index
    # factorial. The commutator leaves one factorial after multiplication.
    out=[Q(0)]*4
    for m,c in a.items():
        if m:
            out[len(m)-1] += c*b.get(m,0)*prod(factorial(k) for k in Counter(m).values())
    return out


def square(x):
    return x*x


def positive(mat):
    r=[row.copy() for row in mat]
    for j,row in enumerate(r):
        check(row[j]>0)
        for i in range(j+1,len(r)):
            v=r[i][j]/row[j]
            for k in range(j+1,len(r)):
                r[i][k]-=v*row[k]


def test():
    ctx.prec=216
    xs=[sum((point(4*i+j) for j in range(4)),()) for i in range(10)]
    a=[polynomial(x) for x in xs]
    n=len(a)
    vals=[real(u[()]) for u in a]
    ds=[[contraction(f,g) for g in a] for f in a]
    c=[real(Q((i+3)**2,64)) for i in range(n)]
    result=[]
    for beta in (Q(1,4),Q(1),Q(8),Q(64)):
        d=[[real(sum(x/beta**(j+1) for j,x in enumerate(ds[i][k])))
            for k in range(n)] for i in range(n)]
        kernel=[[(-real(beta*sum((x-y)**2 for x,y in zip(u,v))/2)).exp()
                 for v in xs] for u in xs]
        residual=[[kernel[i][j]*(d[i][j]-square(vals[i]-vals[j]))
                   for j in range(n)] for i in range(n)]
        positive(residual)
        for reg in (Q(1,256),Q(1,2)):
            f=[(u+real(reg)).sqrt() for u in vals]
            lhs,rhs=arb(0),arb(0)
            for i in range(n):
                for j in range(n):
                    weight=c[i]*c[j]*kernel[i][j]
                    lhs+=weight*square(f[i]-f[j])
                    rhs+=weight*d[i][i]/(2*f[i]**2)
            check(0<lhs<rhs)
            result.append([str(beta),str(reg),(lhs/rhs).str(10)])
    return {"status":"PASS", "points":n, "ambient_coordinates":16, "orders":4,
            "taylor_terms":len(a[0]),"positive_residuals":4,
            "cost_to_bound_ratio":result}


if __name__ == "__main__":
    print(json.dumps(test(),indent=2))
