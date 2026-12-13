"""Independent finite-frequency replay for the O(N) mixed inequality.

This checks the unsimplified rotation formulas using zonal multiplication,
Bessel series and integers on a fixed outward grid. Reads only the table
and Green ceilings in spin_bounds.py. The tail uses a factorial weight
instead of a sign proof. Python 3.12, no third-party modules.
"""
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import factorial
from pathlib import Path
from runpy import run_path

M = 10**18
FIRST = 36


def check(ok, tag):
    if not ok:
        raise ArithmeticError(tag)


class I:
    __slots__ = ("l", "u")

    def __init__(self, l, u):
        check(l <= u, "interval")
        self.l = l
        self.u = u

    @staticmethod
    def of(v):
        if isinstance(v,I):
            return v
        return I((v*M).__floor__(),(v*M).__ceil__())

    def __add__(self, v):
        w = I.of(v)
        return I(self.l+w.l,self.u+w.u)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.u,-self.l)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return v + (-self)

    def __mul__(self, v):
        w = I.of(v)
        products = self.l*w.l, self.l*w.u, self.u*w.l, self.u*w.u
        return I(min(products)//M,-((-max(products))//M))

    __rmul__ = __mul__

    def inverse(self):
        check(self.l>0, "denominator")
        return I(M*M//self.u,-((-M*M)//self.l))

    def __truediv__(self, v):
        return self*I.of(v).inverse()


@lru_cache(maxsize=20000)
def series(N,n,t):
    """x=t/M. Strip off the leading power and factorial of I_(nu+n)."""
    l = u = lo = hi = M
    tt = t*t
    for j in range(1,16):
        den = 2*j*(N+2*n+2*j-2)*M*M
        l = l*tt//den
        u = -((-u*tt)//den)
        lo += l
        hi += u
    check(2*tt <= den,"tail")
    return I(lo,hi+u)


def check_case(d,N,H,a,b,z,t,green):
    Z = 2*d
    U = N*green/2+Q(1,10000)
    check(Q(1,5)<H<U<Q(253,100) and 2<=N<=10 and 6<=Z<=10, "crude bounds")
    check(max(abs(a),abs(b),abs(t),abs(z))<1 and 0<t and 0<z, "coefficients")
    # h_n a_n/a_0 <= K^n/n! and |score_n| <= 10^11 (n+1)^3.
    q = Q(253,100)
    rem = 2*10**11*(FIRST+1)**3*q**FIRST/factorial(FIRST)
    check(q*(FIRST+2)**3/(FIRST+1)**4 < Q(1,2), "geometric")
    check(rem < Q(1,10**8), "weighted tail")
    a,b,z,t,green = map(I.of,(a,b,z,t,green))
    worst = -10*M
    count = 0
    deepest = 0
    waiting = [(I.of(H).l,I.of(U).u,0,tuple(range(FIRST)))]
    while waiting:
        left,right,depth,indices = waiting.pop()
        check(depth<30 and left<right,"subdivision")
        K = I(left,right)
        ic = K.inverse()
        ratios = {}
        shifts = {}
        moments = {}

        def ratio(j):
            if j not in ratios:
                def s(v):
                    return I(series(N,v,left).l,series(N,v,right).u)
                ratios[j] = K*s(j+1)/(s(j)*(N+2*j))
            return ratios[j]

        def neighbours(j):
            if j not in shifts:
                if j==0:
                    shifts[j] = [(1,I.of(1),ratio(0))]
                else:
                    dn = I.of(Q(j,2*j+N-2))
                    shifts[j] = [(j-1,dn,ratio(j-1).inverse()),(j+1,1-dn,ratio(j))]
            return shifts[j]

        def deriv(j,order):
            if order==0:
                return I.of(1)
            if (j,order) not in moments:
                moments[j,order] = sum(w*r*deriv(k,order-1) for k,w,r in neighbours(j))
            return moments[j,order]

        failed = []
        for n in indices:
            g,h,u = [deriv(n,j) for j in [1,2,3]]
            d00 = 2*(1-g)
            d01 = 2*(1-h)
            d11 = 2*(1+g-h-u)
            for j,w,r in neighbours(n):
                x = 1-r
                y = 1+g-r*(1+deriv(j,1))
                mult = w/r
                d00 += mult*x*x
                d01 += mult*x*y
                d11 += mult*y*y
            p,q0 = d00-Z*(1-g), d01-Z*(1-h)
            lower = (Z*Z-2*Z*Z*h + (1+Q(2*(Z-1),N))*Z*h-Q(Z*(Z-1),N*N)
                     +ic*((N-1)*Z*g+2*Z*(N*h-1)))
            first = p-2*(a*p+b*q0)+a*a*d00+2*a*b*d01+b*b*d11
            second = green*d00/2-1-2*z*q0+z*z*(Z*d11-lower)
            val = (second+t*first).u
            if val*10**8 > -501*M:
                failed.append(n)
            else:
                count += 1
                deepest = max(deepest,depth)
                worst = max(val,worst)
        if failed:
            mid = (left+right)//2
            waiting.extend(((left,mid,depth+1,failed),(mid,right,depth+1,failed)))
    return dict(d=d,N=N,verified_modes_times_intervals=count,max_depth=deepest,
                margin_floor_1e9=(-worst*10**9)//M)


if __name__ == "__main__":
    inputs = run_path(str(Path(__file__).with_name("spin_bounds.py")))
    verified = [check_case(*v,inputs["WATSON"][v[0]]) for v in inputs["cases"]()]
    check(len(verified)==12, "number of cases")
    print(json.dumps(dict(status="PASS", tail=FIRST, cases=verified),indent=2))
