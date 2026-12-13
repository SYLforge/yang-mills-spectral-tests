"""Validated Wilson electric actions. Python 3.12 and python-flint 0.9.

All values in the table are 2*I_L in the notation of electric.tex.
The formula using analytic enclosures is proved in the quadrature section.
Use --large for three additional finite lattice sizes.
"""
from argparse import ArgumentParser
from collections import Counter
import itertools
import json

from flint import acb, arb, ctx


def require(ok):
    if not ok:
        raise ArithmeticError("electric action enclosure failed")


def finite(L):
    """Finite sum on the real axis, logarithmic majorant on complex balls."""
    pi = arb.pi()
    transverse = Counter(tuple(sorted((min(i, L-i), min(j, L-j))))
                         for i, j in itertools.product(range(L), repeat=2))
    pairs = [(4*(arb(i)/L).sin_pi()**2+4*(arb(j)/L).sin_pi()**2, count)
             for (i, j), count in transverse.items()]
    require(sum(k for b, k in pairs) == L**2)

    def raw(t):
        total = acb(0)
        for i in range(L):
            a = 4*((t+2*i*pi)/(2*L)).sin()**2
            for b, count in pairs:
                x = a+b
                total += count*(1+x/2+(x*(x+4)).sqrt()/2).log()
        return total

    base = raw(acb(0))

    def integrand(u, analytic):
        t = pi*u**2
        if analytic:
            # On Re(z)>0 the log integral is holomorphic with positive
            # real part. A modulus estimate there avoids huge cancellations.
            z = 2*(t/2).sin()**2
            if not z.real > 0:
                return acb(arb("nan"))
            radius = 4*pi*abs(u)*(pi*L**3*abs(z)/z.real*(1+z.real/2)).sqrt()
            axis = arb(0, radius.upper())
            return acb(axis, axis)
        # Real interval evaluation, including real Gauss nodes.
        if not u.imag.is_zero():
            return acb(arb("nan"))
        return 4*pi*u*(L*(raw(t)-base)).sqrt()

    cut = arb(2)**-40
    a = acb.integral(integrand, cut, 1, abs_tol=arb("1e-26"),
                     rel_tol=arb("1e-26"), eval_limit=32000)
    require(a.imag.contains(0))
    tail = 4*pi*(pi*L**3).sqrt()*cut**3/3
    result = 2*(a.real+arb(0, tail.upper()))
    require(result.rad() < arb("1e-20"))
    return result


def continuum(bound):
    """An absolutely convergent Bessel expansion and its omitted tail."""
    pi = arb.pi()
    shells = Counter(i*i+j*j for i in range(-bound, bound+1)
                     for j in range(-bound, bound+1) if i or j)
    table = {}
    weights = []
    for m in range(1, bound+1):
        w = arb(0)
        for r, count in shells.items():
            key = m*m*r
            if key not in table:
                x = 2*pi*arb(key).sqrt()
                table[key] = x*x.bessel_k(1)/pi
            w += count*table[key]
        weights.append(w)

    def integrand(u, analytic):
        x = u*u
        t = pi*x
        d = 1-x/2
        for m, b in enumerate(weights, 1):
            d += b*t*(m*t/2).sinc()**2
        return 4*pi*pi.sqrt()*x*d.sqrt(analytic=analytic)

    q = (-pi).exp()
    err = 8*q**(bound+1)*((bound+1)-bound*q+1)/(1-q)**3
    # 1-x/2 >= 1/2, so sqrt is 1-Lipschitz here. Integrate
    # 4*pi^(3/2)*u^2*pi*u^2*err from zero to one.
    tail = 4*pi**2*pi.sqrt()*err/5
    a = acb.integral(integrand, 0, 1, abs_tol=arb("1e-44"),
                     rel_tol=arb("1e-44"), eval_limit=25000)
    require(a.imag.contains(0))
    val = 2*(a.real+arb(0, tail.upper()))
    b = sum(weights)-1/(2*pi)+arb(0, err.upper())
    require(val.rad() < arb("1e-38") and b.rad() < arb("1e-39"))
    require(abs(b+arb("0.150523306293838688988844327824239")) < arb("1e-33"))
    return val, b


def tail_constants():
    p = arb.pi()
    # Monotonicity for M=L+1 >= 10.
    require(20/(144*p) > arb(1)/25)
    require(2*(p/20).cos().asinh() > arb(17)/10)
    require(9*10**5*25 < arb(17).exp())
    require((1+arb(1)/10)**5 < (arb(17)/10).exp())
    require(2/(1-(-arb(17)).exp())**2 < 3)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--large", action="store_true")
    args = ap.parse_args()
    ctx.prec = 220
    tail_constants()
    cutoff = [10, 11, 12] if args.large else []
    rows = [(L, finite(L)) for L in [*range(2, 10), *cutoff]]
    limit, b = continuum(32)
    require(arb("12.46372455") < limit < arb("12.46372456"))
    values = [v for _, v in rows]+[limit]
    require(all(a > c for a, c in zip(values, values[1:])))
    print(json.dumps({"status": "PASS", "twice_I_L": {k: v.str(22) for k, v in rows},
                      "twice_I_limit": limit.str(39),
                      "first_correction_crosscheck": b.str(38),
                      "strict_decrease_from": 9}, indent=2))


if __name__ == "__main__":
    main()
