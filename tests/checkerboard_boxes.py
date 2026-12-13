"""Sign bounds for cubic finite sections. Use --large for side 512 and 1024.

Requires python-flint 0.9. The calculation applies to the limiting matrix.
It proves a negative Rayleigh quotient at one spacing and a positive lower
bound at the other. It does not diagonalize a billion by a billion matrix.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from pathlib import Path
import runpy
from flint import arb, ctx, fmpz_poly

folded = runpy.run_path(str(Path(__file__).with_name("checkerboard.py")))["folded"]

TESTS = [(12,"5.01630","5.02321"), (16,"5.05206","5.05457"),
         (32,"5.08810","5.08834"), (64,"5.097589","5.097611"),
         (128,"5.1000282","5.1000305"), (256,"5.10064719","5.10064750")]
LARGE = [(512,"5.10080317","5.10080323"),
         (1024,"5.100842329","5.100842335")]


def require(ok):
    if not ok:
        raise ArithmeticError("sign not certified")


def sine_weights(n, unit):
    k = arb.pi()/(n+1)
    vals = [0]*((n-1)**2+1)
    vals[0] = unit
    for m in range(1,n):
        value = ((n-m)*(k*m).cos()+(k*(m+1)).sin()/k.sin())/(n+1)
        weight = (value*unit).floor().unique_fmpz()
        require(weight is not None and 0 <= weight < unit and 0 < value < 1)
        vals[m*m] = 2*int(weight)
    return fmpz_poly(vals)**3


def signed_trial(n, a):
    # A uniform error 1/unit per one-dimensional autocorrelation.
    unit = 2**80
    coeffs = sine_weights(n, unit)
    A, B = a.numerator**2, a.denominator**2
    W = 2**120
    scale = 10**8*W*B**4
    count = 0
    total = 0
    for i, v in enumerate(coeffs):
        if not v:
            continue
        y = A*i
        value = (5*(scale//(y+121*B)**4)
                 - (scale//(y+100*B)**4) - 4*(scale//(y+144*B)**4))
        total += int(v)*(-value if i % 2 else value)
        count += 1
    # Each entry is bounded by 5/2. Three factors in [0,1] cost at
    # most 3/unit. Kernel rounding is at most 10/(4W).
    err = (2*n-1)**3 * (Q(15, 2*unit) + Q(10, 4*W))
    return Q(total, 4*unit**3*W)+err, count


def signs(n, left, right):
    require(5 <= Q(left) < Q(right) <= 6)
    corner, _, c = folded(arb(right))
    bound = corner+3*c*(2-2*(arb.pi()/(n+1)).cos())
    require(c>0 and bound>0)
    top, count = signed_trial(n, Q(left))
    require(top < 0)
    ceiling = -((-top*10**18)//1)
    require(ceiling < 0)
    return {"n":n, "sites":n**3, "radii":count,
            "negative_at":left, "upper_times_1e18":ceiling,
            "positive_at":right, "positive_lower_estimate":str(bound)}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    ctx.prec = 240
    cases = TESTS + (LARGE if parser.parse_args().large else [])
    print(json.dumps({"status":"PASS", "cases":[signs(*r) for r in cases]},indent=2))
