"""Rigorous infinite-lattice Maxwell coefficients for Wilson rectangles.

Evaluate the compact interval by nonnegative Bessel series and atomic
moments. Integrate a Laplace expansion with explicit absolute tail errors.
All non-integer numerical operations use Arb from python-flint 0.9.
"""
from functools import lru_cache
from math import comb
import json
from flint import arb, arb_poly, fmpz_poly, ctx


T = 128
J = 44
MAX = 16


def require(ok):
    if not ok:
        raise ArithmeticError("Green integral enclosure failed")


@lru_cache(maxsize=None)
def bessel_series(n, M, T=T):
    # I_n(Tx) up through x^M.
    v = arb(1)
    for k in range(1, n+1):
        v = v*T/(2*k)
    c = [arb(0)]*(M+1)
    for k in range((M-n)//2+1):
        c[2*k+n] = v
        v = v*T*T/(4*(k+1)*(n+k+1))
    return arb_poly(c)


@lru_cache(maxsize=None)
def chebyshev(n):
    if n == 0:
        return fmpz_poly([1])
    if n == 1:
        return fmpz_poly([1, -1])
    return 2*chebyshev(1)*chebyshev(n-1)-chebyshev(n-2)


@lru_cache(maxsize=None)
def laplace(n, T=T, J=J):
    # exp(-t) I_n(t) as t^(-1/2) times a polynomial in 1/t.
    require(0 <= n <= MAX)
    p = arb.pi()
    c = arb_poly([arb(comb(2*k, k))/8**k for k in range(J)])
    poly = arb_poly(chebyshev(n))*c
    require(poly.degree() < T)
    scale = p*arb(2).sqrt()
    g = p.sqrt()
    values = []
    norm = arb(0)
    for j, a in enumerate(poly):
        values.append(a*g/scale)
        norm += abs(a)
        g *= arb(j)+arb(1)/2
    rel = 2*arb(comb(2*J, J))/8**J * (arb(J)+arb(1)/2).gamma()/scale
    exp = 1+norm/((T-poly.degree())*scale)
    return arb_poly(values), rel, exp


@lru_cache(maxsize=None)
def body(d, T=T):
    M = 2*d*T
    a = arb(d*T)
    small = (-a).exp()
    v = (1-small)/a
    moment = [v*T/2]
    for j in range(1, M+1):
        v = (j*v-small)/a
        moment.append(v*T/2)
    require(all(x > 0 for x in moment))
    # Nonnegative coefficient majorant exp(d t), Chernoff with factor 2.
    err = T* a.exp() / (arb(2)**(M+1))
    return M, moment, err


@lru_cache(maxsize=None)
def green(indices, T=T, J=J):
    d = len(indices)
    require(d in (3, 4))
    M, moment, err = body(d, T)
    compact = arb_poly([1])
    tail = arb_poly([1])
    point = arb(0)
    integrated = arb(0)
    for n in indices:
        compact = (compact*bessel_series(n, M, T)).truncate(M+1)
        poly, r, e = laplace(n, T, J)
        tail = tail*poly
        u = r/(arb(T)**J * arb(T).sqrt())
        v = e*(-arb(T)).exp()
        point += u+v
        integrated += u*T/(arb(J)-arb(1)/2)+v
    # A telescoping product of d Bessel factors, each of modulus <= 1.
    err += integrated*(1+point)**(d-1)/2
    val = sum(a*b for a, b in zip(compact, moment))
    k = arb(d)/2-1
    for i, a in enumerate(tail):
        val += a/(2*(k+i)*arb(T)**(k+i))
    require(0 < err < arb("1e-39"))
    val += arb(0, err.upper())
    require(val > 0 and val.rad() < arb("1e-37"))
    return val


def g4(i, j):
    return green((0, 0, min(i, j), max(i, j)))


def energy(l, t):
    def pair(m, b):
        return 2*sum((1 if i == 0 else 2)*(m-i)*(g4(i, 0)-g4(i, b)) for i in range(m))
    return pair(l, t)+pair(t, l)


def main():
    ctx.prec = 580
    g3 = green((0, 0, 0))
    require((6*(g3-green((0, 0, 1)))).contains(1))
    require((8*(g4(0, 0)-g4(1, 0))).contains(1))
    require(energy(1, 1).contains(arb(1)/2))
    require(arb(".252731") < g3 < arb(".252732"))
    table = []
    for l, t in [(1, 1), (1, 2), (2, 2), (2, 3), (4, 4), (4, 8), (8, 8),
                 (8, 16), (16, 16)]:
        q = energy(l, t)
        require(0 < q < 2*(l+t)*g3 and q.rad() < arb("1e-33"))
        table.append([l, t, q.str(32), (q*3/2).str(32)])
    print(json.dumps({"status": "PASS", "G3": g3.str(37), "G4": g4(0, 0).str(37),
                      "fundamental_su2": (3*g3).str(36),
                      "fundamental_su3": (8*g3).str(36),
                      "columns": ["l", "t", "current_energy", "su2_loss_coefficient"],
                      "rectangles": table}, indent=2))


if __name__ == "__main__":
    main()
