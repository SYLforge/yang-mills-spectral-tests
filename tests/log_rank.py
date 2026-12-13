"""Certified controls for the logarithmic-time spatial rank paper.

The inputs are continuum two-point laws, not Monte Carlo samples. Arb
encloses the input lags. All checks on the proposed triangular congruence
use exact integers. Use python-flint 0.9 and --large for the longer test.
"""
from argparse import ArgumentParser
from flint import arb, ctx, fmpz_poly
import json

BITS = 144
D = 1 << BITS


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def nearest(x):
    k = (x.mid()+arb("0.5")).mid().floor().unique_fmpz()
    require(k is not None and (x-k).abs_upper() <= 1, "input enclosure")
    return int(k)


def controls(n):
    t = 1+arb(n).log()
    pi = arb.pi()
    m = arb(13)/20

    def values(s, x2):
        y = s*s+x2
        r = y.sqrt()
        return (1/y,
                (3*s**4-10*s*s*x2+3*x2*x2)/(3*y**6),
                (1+m*r)*(m*(1-r)).exp()/((1+m)*r**3))

    rows = [[], [], []]
    for i in range(n):
        x2 = (pi*i)**2
        a = values(t,x2)
        b = values(t+1,x2)
        for row, v, w in zip(rows, a, b):
            row.append((v-w)*D)
    return rows, D/(36*n*t**8)


def congruence(inputs, shift, ridge=False):
    """Check inertia and an optional log determinant by a posteriori residuals."""
    n = len(inputs)
    r = list(inputs)
    r[0] += shift
    r = [nearest(x) for x in r]
    diag = []
    a = [D]
    l1 = 0
    err = 0
    for k in range(n):
        # a[0] multiplies site k and a[j] multiplies site k-j.
        l1 = max(l1,sum(map(abs,a)))
        prod = fmpz_poly(a)*fmpz_poly(r[k::-1]+r[1:k+1])
        p = int(prod[k])
        require(p != 0, "zero pivot in proposal")
        diag.append(p)
        # Columns k-j for j = 1,...,k. Check all, regardless of how
        # the row was obtained. Missing high coefficients are zeros.
        resid = prod.coeffs()[k+1:2*k+1]
        if resid:
            err = max(err,int(max(map(abs,resid))))
        if k+1<n:
            q = -sum(x*y for x,y in zip(a, r[k+1:0:-1]))
            a = [D]+[x+(q*y)//p for x,y in zip(a[1:]+[0],reversed(a))]
    # The true T is enclosed by r/D with entry errors <= 1/D.
    # The diagonal model for L T L^t has entries diag[k]/D^2.
    bound = n*l1*(err+l1)
    minimum = D*min(map(abs,diag))
    require(bound < minimum, "residual too large for inertia")
    result = {"above":sum(x>0 for x in diag),
              "relative_error_bits":(minimum//max(1,bound)).bit_length()-1}
    if ridge:
        require(result["above"] == n, "ridge must be positive")
        ball = arb(0,arb(bound)/D**3)
        estimate = sum(((arb(x)/D**2+ball)*n).log() for x in diag)/(n*arb(n).log())
        require(estimate.rel_accuracy_bits() >= 40, "log enclosure")
        result["logdet_exponent"] = estimate.str(14)
    return result


def examples(n):
    rows, eta = controls(n)
    out = {}
    for tag, values in zip(("massless", "energy", "massive"),rows):
        raw = congruence(values,-arb(D)/n)
        lower = congruence(values,-eta)
        ridge = congruence(values,arb(D)/n,True)
        out[tag] = {"raw":raw, "lower_threshold":lower, "ridge":ridge}
        require(0 <= raw["above"] <= lower["above"] <= n, "thresholds out of order")
    require(out["energy"]["raw"]["above"] == 0, "energy count")
    require(out["energy"]["lower_threshold"]["above"] == n, "normalized count")
    return out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--large",action="store_true")
    ns = [16,64,256] + ([512,1024,2048] if parser.parse_args().large else [])
    ctx.prec = BITS+100
    print(json.dumps({"status":"PASS", "bits":BITS,
                      "rows":{n:examples(n) for n in ns}},indent=2))
