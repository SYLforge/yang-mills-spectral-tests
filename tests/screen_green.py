"""Enclose the three-dimensional Dirichlet crossover function at the center.

Split the heat integral. For small time use signed images, for large time
use positive odd frequencies. All nonsymbolic bounds are Arb intervals.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import runpy

from flint import arb,ctx


def require(ok):
    if not ok:
        raise ArithmeticError("image or eigenvalue enclosure")


def multiplicities(axis):
    return Counter(sum(x*x for x in a) for a in product(axis,repeat=3))


def shell_bound(x):
    # For k>=x>1, successive k^2 exp(-pi*k^2) have ratio below 1/2.
    require(x>=2)
    return 2*x*x*(-arb.pi()*x*x).exp()


def crossover(z,cut=6):
    pi = arb.pi()
    half = pi.sqrt()
    t = 1/pi
    v = z/half
    def image(n,w):
        d = arb(n).sqrt()
        return half/(2*d)*((2*d*w).exp()*(d*half+w/half).erfc()+
                          (-2*d*w).exp()*(d*half-w/half).erfc())
    small = -2*half*(1-(-z*z*t).exp())+2*z*half*v.erf()
    for n,m in multiplicities(range(-cut,cut+1)).items():
        if n:
            small += (-1)**n*m*(image(n,arb(0))-image(n,z))
    small /= (4*pi)**(arb(3)/2)
    large = arb(0)
    for n,m in multiplicities(range(1,2*cut,2)).items():
        y = pi*pi*n/4
        large += m*((-y*t).exp()/y-(-(y+z*z)*t).exp()/(y+z*z))
    # A shell of images contains at most 26*k^2 terms. For each image
    # use sqrt(pi)*erfc(sqrt(pi)*k)/k <= 2*exp(-pi*k^2).
    # In the frequency sum the first omitted maximum index is 2*cut+1.
    # At odd 2*k+1 there are 3*k^2+3*k+1 <= 7*k^2 triples.
    bound = 52*shell_bound(cut+1)+7*shell_bound(cut)
    require(bound<arb("1e-43"))
    result = small+large+arb(0,bound.upper())
    require(result.is_finite() and result>0 and result.rad()<arb("1e-39"))
    return result


def finite(s,z):
    """Return s times the exact finite-lattice Green difference."""
    lam = [4*s*s*(arb.pi()*j/(4*s)).sin()**2 for j in range(1,2*s,2)]
    f = arb(0)
    for i,j,k in product(lam,repeat=3):
        q = i+j+k
        f += z*z/(q*(q+z*z))
    return f


def run():
    ctx.prec = 580
    g = runpy.run_path(str(Path(__file__).with_name("wilson_green.py")))["green"]
    m2 = 8*(2*g((0,0,0,0))-arb(1)/4)
    ctx.prec = 224
    mu = m2.sqrt()
    rate = mu/(4*arb.pi())
    table = []
    old = arb(0)
    for num,den in ((1,4),(1,2),(1,1),(2,1),(4,1),(8,1),(16,1),(64,1)):
        t = arb(num)/den
        z = mu*t
        A = crossover(z)
        require(crossover(z,7).overlaps(A))
        b = A/t
        require(0<=old<b<rate)
        old = b
        v = 1/(1+4*z*z/(3*arb.pi()**2))
        table.append([num/den,b.str(23),v.str(23)])
    rows = []
    for t in (1,4):
        z = mu*t
        v = crossover(z)
        for s in (4,8,16,32):
            a = finite(s,z)
            require(a>v and a-v<z*z/s)
            rows.append([t,s,a.str(21),(s*(a-v)/(z*z)).str(21)])
    return dict(status="PASS",green_bits=580,working_bits=ctx.prec,
                mu_sq=m2.str(28),mu=mu.str(28),
                bulk_coefficient=rate.str(28),
                columns=["s_over_sqrt_beta","F_over_ratio","first_mode"],
                values=table,finite_columns=["ratio","s","s_times_drop","scaled_error"],
                finite=rows)


if __name__=="__main__":
    print(json.dumps(run(),indent=2))
