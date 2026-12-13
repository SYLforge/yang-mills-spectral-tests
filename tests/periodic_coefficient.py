"""Certified finite-size coefficient for the low spectrum of the Wilson transfer.

Arb arithmetic for the nonzero-mode Hessian and its infinite-size limit.
The all-size sign test uses an additional rational sum and its analytic tail.
Run with Python 3.12 and python-flint 0.9. No spectrum is fitted from data.
"""
import json
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from flint import arb, ctx


def require(test):
    if not test:
        raise ArithmeticError("failed Wilson coefficient enclosure")


def finite(L):
    # Symmetrize the second derivative over the three propagation directions.
    # Signed permutations of lattice frequencies require just one square root.
    orbit = [(0, 1)] + [(i, 1 if 2*i == L else 2) for i in range(1, L//2+1)]
    cosines = [(arb(2*i)/L).cos_pi() for i, _ in orbit]
    total = arb(0)
    count = 0
    for i, j, k in combinations_with_replacement(range(len(orbit)), 3):
        if k == 0:
            continue
        a, b, c = (cosines[l] for l in (i, j, k))
        stabilizer = 6 if i == k else (2 if i == j or j == k else 1)
        mult = 6//stabilizer * orbit[i][1]*orbit[j][1]*orbit[k][1]
        count += mult
        d = 6-2*(a+b+c)
        s = d*(d+4)
        # f'(d) = 1/sqrt(s), f''(d) = -(d+2)/s^(3/2)
        total += mult*((a+b+c)-2*(d+2)*(3-a*a-b*b-c*c)/s)/s.sqrt()
    require(count == L**3-1)
    return total/(3*L)


def unsymmetrized(L, w):
    vals = [4*(arb(i)/L).sin_pi()**2 for i in range(L)]
    a = arb(0)
    for i in range(L):
        shift = 4*((2*i*arb.pi()+w)/(2*L)).sin()**2
        for j in range(L):
            for k in range(L):
                if i+j+k:
                    a += 2*((shift+vals[j]+vals[k]).sqrt()/2).asinh()
    return a


def all_large():
    M = 16
    # Compare cosh(2M asinh(sqrt(d)/M)) with T_M(1+2d/M^2).
    # Each rational rectangle is rounded upward to a multiple of 2^-64.
    unit = 2**64
    ticks = 0
    for k in range(1, M+1):
        for j in range(8*M):
            d = (8 if 4*k <= M else 4)*k*k+Q(j*j, 64)
            a = 1 + 2*d/(M*M)
            # Chebyshev doubling, M=16.
            for _ in range(4):
                a = 2*a*a-1
            rect = Q(4*k, 8)/(a-1)
            ticks += (rect.numerator*unit + rect.denominator-1)//rect.denominator
    # Bound max(k,v) >= M using (M/(2 max(k,v)))^(2M).
    tail = 16*Q(1, 2**(2*M))*(
        Q((M*(M+1)//2)*M, 2*M-1) + Q(2*M*M**3, (2*M-1)*(2*M-3)))
    axial = 1/((arb.pi()/(2*M)).tan() * M*arb(32).sqrt())
    require(axial > arb("0.112"))
    require(Q(ticks, unit)+tail < Q(1, 20))
    return dict(min_period=M, total_ticks=ticks, unit=unit, tail=str(tail),
                axial_min=axial.str(18))


def limiting(n):
    # Integral over the continuous temporal momentum by a Bessel transform.
    # The tail is bounded by sum_{max(k,m)>n} 8 k exp(-pi k m).
    p = arb.pi()
    total = -1/(2*p)
    cache = {}
    for i in range(n+1):
        for j in range(i, n+1):
            if j == 0:
                continue
            a = 2*p*arb(i*i+j*j).sqrt()
            mult = 4 if i == 0 or i == j else 8
            for m in range(1, n+1):
                key = m*m*(i*i+j*j)
                if key not in cache:
                    x = a*m
                    cache[key] = x*x.bessel_k(1)/p
                total += mult*cache[key]
    q = (-p).exp()
    # k m >= k + m - 1, then a union bound over the two tails.
    err = 8*q**(n+1)*((n+1)-n*q+1)/(1-q)**3
    require(0 < err < arb("1e-39"))
    return total + arb(0, err.upper())


def main():
    ctx.prec = 212
    rows = {}
    for L in [*range(2, 17), 24, 32, 48, 64, 96, 128]:
        b = finite(L)
        require(b.rad() < arb("1e-48"))
        if L == 2:
            require(arb("0.00127") < b < arb("0.00128"))
        else:
            require(-arb(1)/5 < b < -arb(3)/50)
        if L <= 6:
            w = arb("1e-14")
            z = L*(unsymmetrized(L, w)+unsymmetrized(L, -w)
                   -2*unsymmetrized(L, arb(0)))/(2*w*w)
            require(abs(z-b) < arb("1e-26"))
        rows[str(L)] = b.str(36)
    limit = limiting(32)
    require(-arb(1)/5 < limit < -arb(3)/50)
    result = {"status": "PASS", "b": rows, "rational": all_large(),
              "b_infinity": limit.str(40), "cross_checks": 5}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
