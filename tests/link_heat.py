"""Radius zero under a flat exterior, integrated over the SU(2) group.

Arb enclosures test the leading heat coefficient, its accumulation along a
line, a high-spin scaling window, and a deliberately incorrect variance.
"""
from math import isqrt
import json
from flint import arb,ctx


def require(ok):
    if not ok:
        raise ArithmeticError("one-link comparison")


def verify(k,l):
    ctx.prec = 176
    while ctx.prec<=11264:
        b = k.bessel_i(l+1)/k.bessel_i(1)
        if b.is_finite() and b>0 and b<1 and b.rad()<arb("1e-28"):
            return b
        ctx.prec *= 2
    raise ArithmeticError("inconclusive interval")


def main():
    rows = []
    n = h = p = 0
    maxbits = 0
    for a in range(3,19):
        beta = 2**a
        k = arb(6*beta)
        b = verify(k,1)
        # The score is proportional to a single imaginary coordinate.
        tangent = b/k
        radial = 1-b*b-3*tangent
        require(arb(1)<k*k*radial<arb(2))
        require(abs(beta*tangent-arb(1)/6)<arb(1)/(20*beta))
        require(abs(beta*tangent-arb(1)/4)>arb(2)/25)
        along = b**beta
        require(abs(along-(-arb(1)/4).exp())<arb(1)/(30*beta))
        for l in range(1,17):
            c = l*(l+2)
            v = verify(k,l)
            target = (-arb(c)/(2*k)).exp()
            require(abs(v-target)<arb(c*c)/(k*k))
            require(abs(v**beta-target**beta)<arb(c*c)*beta/(k*k))
            n += 1
            maxbits = max(maxbits,ctx.prec)
        for m in range(1,5):
            l = isqrt(6*beta*m)
            c = l*(l+2)
            v = verify(k,l)
            require(abs(v-(-arb(c)/(2*k)).exp())<2/k)
            maxbits = max(maxbits,ctx.prec)
            h += 1
        # Positive-order Bessel ratios satisfy the three-term recurrence.
        for l in (2,5,9,16):
            t = verify(k,l-1)-verify(k,l+1) - 2*(l+1)*verify(k,l)/k
            require(t.is_finite() and t.contains(0) and t.rad()<arb("1e-22"))
            p += 1
        if a in (3,8,13,18):
            rows.append([beta,float(beta*tangent),float(k*k*radial),float(along)])
    print(json.dumps(dict(status="PASS",low_spin=n,scaled_spin=h,
                          recurrence_enclosures=p,max_precision=maxbits,
                          columns=["beta","beta_E_imag2","k2_var_scalar",
                                   "mean_for_beta_links"],rows=rows),indent=2))


if __name__=="__main__":
    main()
