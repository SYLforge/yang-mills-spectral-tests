"""Integer certificate directly on the spatial grid. Standard library only.

The cube is summed using a generating polynomial. All contributions are
rounded outwards and the omitted alternating terms are bounded as in the
paper. There are no Bessel, exponential, trigonometric or floating evaluations.
"""
from fractions import Fraction as Q
import json


def require(cond):
    if not cond:
        raise ArithmeticError("insufficient margin")


def counts(j):
    # Coefficients of (1+2*z+2*z^4+...+2*z^(j*j))^3.
    # Choose byte slots so that even their sum fits in a single slot.
    side = 2*j+1
    size = (int(side**3).bit_length()+7)//8
    data = bytearray((j*j+1)*size)
    data[0] = 1
    for k in range(1, j+1):
        data[k*k*size] = 2
    n = int.from_bytes(data, "little")**3
    data = n.to_bytes((3*j*j+1)*size, "little")
    seq = [int.from_bytes(data[i:i+size], "little") for i in range(0,len(data),size)]
    require(sum(seq)==side**3 and sum(seq[::2])-sum(seq[1::2])==(-1)**j)
    return [(r, (-1)**r*m) for r, m in enumerate(seq) if m]


def interval(a, j, shells):
    unit = 2**160
    A, B = a.numerator**2, a.denominator**2
    scale = unit*10**8*B**4
    P = U = W = 0
    for n, multiplicity in shells:
        for s, weight in ((10,-1), (11,5), (12,-4)):
            y = B*s*s+A*n
            z = y**4
            v = weight*multiplicity
            P += v*(scale//z)
            U += v*((scale*A*n)//(z*y))
            W += v*((scale*n)//z)
    # Each integer division makes an error strictly less than one.
    roundoff = Q(10*(2*j+1)**3,4*unit)
    p = Q(P,4*unit)
    u = Q(U,4*unit)
    w = Q(W,4*unit)
    # The alternating tail of each (s^2+a^2*n)^(-b) has absolute value
    # at most 6 / (s^2+a^2*(j+1)^2)^b. For P use the extra cancellation
    # between the three heights via the bound |B(u)| <= 23*u.
    z0 = 100+a*a*(j+1)**2
    errp = roundoff + 6*4*23*10**8/z0**5
    total = 6*Q(5,2)*10**8
    erru = roundoff + total*(1/z0**4+144/z0**5)
    errw = roundoff + total*(1/z0**3+144/z0**4)/(a*a)
    return (p-errp, p+errp), (-8*(u+erru)/a, -8*(u-erru)/a), (-(w+errw)/6, -(w-errw)/6)


def digits(pair, n):
    k = 10**n
    return {"scale":k, "floor":int(pair[0]*k//1), "ceiling":int(-((-pair[1]*k)//1))}


def verify():
    j = 192
    q = counts(j)
    lo = Q("5.100855406611406")
    hi = Q("5.100855406611407")
    L, d, c = interval(lo, j, q)
    R, _, _ = interval(hi, j, q)
    require(L[1] < 0 < R[0])
    require(Q("0.003232903") < d[0] <= d[1] < Q("0.003232905"))
    require(Q("0.001499580") < c[0] <= c[1] < Q("0.001499583"))
    return {"status":"PASS","cube_radius":j, "points":(2*j+1)**3, "distinct_radii":len(q),
            "lower":str(lo), "upper":str(hi),
            "left":digits(L,21),"right":digits(R,21),
            "slope_at_lower":digits(d,15), "curvature_at_lower":digits(c,15)}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
