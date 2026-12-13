"""The axis force expansion and eventual derivative sign. Rational and Arb checks."""
from fractions import Fraction as Q
from importlib.util import spec_from_file_location, module_from_spec
from math import factorial as fac, comb
from pathlib import Path
import json
from flint import arb, ctx


def kernel():
    spec = spec_from_file_location("wilson_green", Path(__file__).with_name("wilson_green.py"))
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.green


def mul(a, b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(len(a))]


def angular(n):
    def moment(i, j):
        return Q(fac(2*i)*fac(2*j), 4**n*fac(i)*fac(j)*fac(n))
    return sum(Q(comb(2*i, i)*comb(2*(n-i), n-i), 4**n)*moment(i, n-i)
               for i in range(n+1))


def series(deg):
    # Powers are in omega^2. z=sinh(omega/2)^2.
    z = [0]+[Q(1, 2*fac(2*k)) for k in range(1, deg+1)]
    v = [Q(1, 4**k*fac(2*k+1)) for k in range(deg+1)]
    h = [Q(0)]*(deg+1)
    for k in range(deg+1):
        weight = angular(k)
        h = [x+weight*y for x, y in zip(h, v)]
        v = mul(v, z)
    return h, [x*fac(2*k+1) for k, x in enumerate(h)]


def partial(a, k):
    return sum(a**j/fac(j) for j in range(k+1))


def derivative_tail(j, h, c):
    u = Q(31, 2)
    a = Q(3, 2)*u
    m = 2+2*j
    assert a > m+2
    upper = sum(h[k]*u**(m-2*k)*fac(2*k+2)*partial(a, 2*k+2)
                for k in range(j+2))/partial(a, 96)
    assert upper < 2*c[j+1]
    return [j, float(upper), float(2*c[j+1])]


def main():
    ctx.prec = 580
    green = kernel()
    h, c = series(8)
    assert c[:3] == [1, 1, Q(137, 32)]
    tails = [derivative_tail(j, h, c) for j in range(4)]
    data = []
    full = []
    for s in range(1, 16):
        u = arb(s)+arb(1)/2
        d = green((0, 0, s))-green((0, 0, s+1))
        row = [4*arb.pi()*u*u*d]
        for coef in c[:3]:
            row.append((row[-1]-arb(coef.numerator)/coef.denominator)*u**2)
        assert all(x.rad() < arb("1e-24") for x in row)
        full.append(row)
        data.append([s, *[x.str(16) for x in row]])
    for j, first_decrease in enumerate([1, 3, 4]):
        for s in range(1, 15):
            a, b = full[s-1][j], full[s][j]
            assert (a > b if s >= first_decrease else a < b)
    for s in range(1, 15):
        a, b = full[s-1][3], full[s][3]
        assert (a > b if s == 1 or s >= 6 else a < b)
    assert full[1][3] > -16 and full[5][3] < 71
    assert full[0][1] > arb(".49") and full[2][1] < arb("1.44")
    assert full[1][2] > 0 and full[3][2] < 7
    print(json.dumps({"status": "PASS", "coefficients": list(map(str, c)),
                      "upper_derivative_tail_and_margin": tails,
                      "columns": ["s", "B", "F1", "F2", "F3"], "axis": data}, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run without optimization")
    main()
