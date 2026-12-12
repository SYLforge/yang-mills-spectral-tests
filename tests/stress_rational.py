"""Independent verifier for the stress-data collisions. Python stdlib only.

This program never evaluates a floating-point number. A uniform grid of
rational intervals bounds four positive power series. A rational approximate
inverse and a global bound on the second derivative certify a fixed point.
See the energy-density note for the argument.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
import json

SCALE = 10**105


def check(condition, what):
    if not condition:
        raise ArithmeticError(what)


class Interval:
    """[lo/SCALE, hi/SCALE] with outward rounding, including negative values."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        check(isinstance(lo, int) and isinstance(hi, int) and lo <= hi, "interval")
        self.lo, self.hi = lo, hi

    @classmethod
    def of(cls, n):
        if isinstance(n, cls):
            return n
        check(isinstance(n, (int, Q)), "exact rational required")
        return cls(n*SCALE//1, -(-n*SCALE//1))

    def __add__(self, b):
        b = self.of(b)
        return Interval(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return (-self)+b

    def __mul__(self, b):
        b = self.of(b)
        v = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Interval(min(v)//SCALE, -(-max(v)//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, n):
        check(isinstance(n, int) and n > 0, "integer denominator")
        return Interval(self.lo//n, -(-self.hi//n))

    def mid(self):
        return Q(self.lo+self.hi, 2*SCALE)

    def magnitude(self):
        return Q(max(abs(self.lo), abs(self.hi)), SCALE)


iv = Interval.of


@lru_cache(None)
def small_log(x):
    """For 1 <= x <= 2 use 2 atanh((x-1)/(x+1))."""
    check(isinstance(x, Q) and 1 <= x <= 2, "log range")
    z = iv((x-1)/(x+1))
    acc, power, step = iv(0), z, z*z
    for k in range(115):
        acc += 2*power/(2*k+1)
        power *= step
    # All terms positive. The tail is bounded by 2*z^231/(1-z^2).
    return acc+Interval(0, 3*power.hi)


def log_positive(x):
    check(isinstance(x, Q) and x > 0, "log input")
    j = 0
    while x < 1:
        x *= 2
        j -= 1
    while x >= 2:
        x /= 2
        j += 1
    return small_log(x)+j*small_log(Q(2))


def series(x, count):
    # a_j = (x/2)^(2j)/(j!)^2. Return sums with weights 1, H_j, j, j H_j.
    check(0 < x <= count, "tail ratio")
    u, a, h = iv(x*x/4), iv(1), iv(0)
    p = q = r = s = iv(0)
    for j in range(count):
        p += a
        q += h*a
        r += j*a
        s += j*h*a
        h += iv(1)/(j+1)
        a = a*u/((j+1)**2)
    # j^2 a_j majorizes all four terms for j>=count. Consecutive
    # majorants have ratio u/j^2 <= 1/4.
    tail = Interval(0, 2*count**2*a.hi)
    return tuple(val+tail for val in (p,q,r,s))


@lru_cache(None)
def gamma_interval():
    # K_0(x) = sum H_j a_j - (log(x/2)+gamma) I_0(x).
    # At x=200 its cosh integral is positive and < 1 by cosh t>=1+t^2/2.
    p,q,_,_ = series(Q(200), 540)
    check(q.lo > SCALE and p.lo > 0, "gamma division")
    frac = Interval((q.lo-SCALE)*SCALE//p.hi, -(-q.hi*SCALE//p.lo))
    g = frac-log_positive(Q(100))
    check(g.hi-g.lo < SCALE//10**80, "gamma precision")
    return g


def profile(x):
    check(isinstance(x, Q) and x > 0, "positive decimal argument")
    p,q,r,s = series(x, 110)
    h = log_positive(x/2)+gamma_interval()
    k0 = q-h*p
    y = p+2*(h*r-s)  # -x*K_0'(x)
    a = iv(x)
    z = a*a*k0+2*y
    w = a*a*y+3*z
    value = (w*w+3*z*z+a*a*a*a*y*y-2*a*a*z*z)/48
    deriv = 5*a*(a*a*y*y-z*z)/24
    check(value.lo > 0 and deriv.hi < 0, "positivity and monotonicity")
    return value, deriv


def inverse(matrix):
    """Exact row reduction. The input equals the midpoints of derivative boxes."""
    n = len(matrix)
    aug = [row[:] + [Q(i == j) for j in range(n)] for i,row in enumerate(matrix)]
    for k in range(n):
        i = max(range(k,n), key=lambda i: abs(aug[i][k]))
        aug[i],aug[k] = aug[k],aug[i]
        piv = aug[k][k]
        check(piv != 0, "invertible midpoint matrix")
        aug[k] = [v/piv for v in aug[k]]
        for i in range(n):
            if i != k:
                aug[i] = [a-aug[i][k]*b for a,b in zip(aug[i],aug[k])]
    check(all(row[j] == int(i == j) for i,row in enumerate(aug) for j in range(n)),
          "exact inverse")
    return [row[n:] for row in aug]


# The displayed digits define exact rational centers, never measured data.
CASES = (
    ("0.2","0.36 1.15 2.80",
     "0.259818512393125914894736 1.19126530030292845694078 2.71934521608884662605277"),
    ("0.06","0.11 0.2365 0.4108 0.633 0.903 1.2208 1.5865 2",
     "0.0750968387917525150000932 0.255930062328243276688223 0.388559484060337751293176 "
     "0.669185325540210403299372 0.849370435598409670010515 1.32287314594152820469426 "
     "1.47624248270625621493077 2.04269213982925347415847"),
    ("0.03","0.05 0.099 0.1645 0.2467 0.3453 0.4606 0.5924 0.7408 0.9057 1.0873 1.2853 1.5",
     "0.0313349855303198775740387 0.107490964306713599889871 0.157118224146116673847215 "
     "0.253238384472667943362079 0.338557889165814682316856 0.467906495708045003883327 "
     "0.584447735582177558073660 0.748977968499081526954669 0.898193041076070099336576 "
     "1.09256540029176112204855 1.28263717148517536521322 1.50063677136155558287594"),
)


def certify(gap, heavy, centers):
    g = Q(gap)
    h = list(map(Q, heavy.split()))
    c = list(map(Q, centers.split()))
    n = len(c)
    radius = Q(1,10**14)
    check(n == len(h) and min(c)-radius > g > 0 and min(h) > 0, "spectrum")
    jac, vals = [], []
    for t in range(1,n+1):
        contact = [profile(t*m) for m in c]
        target = 1+sum(profile(t*m)[0] for m in h)
        vals.append(profile(t*g)[0]+sum(y for y,_ in contact)-target)
        jac.append([t*d for _,d in contact])
    mat = [[v.mid() for v in row] for row in jac]
    inv = inverse(mat)
    invnorm = max(sum(abs(v) for v in row) for row in inv)
    jerror = max(sum(Q(v.hi-v.lo,2*SCALE) for v in row) for row in jac)
    residual = max(v.magnitude() for v in vals)
    # ||J(y)-mat||_inf <= jerror + n * 5 n^2 radius by |F''|<=5.
    contraction = invnorm*(jerror + 5*n**3*radius)
    inclusion = invnorm*residual/radius+contraction
    check(inclusion < 1, "strict contraction into the box")
    check(512*g > 15, "late argument")
    # For x>=15, K_1(x)<K_2(x)<e^(-x), F decreasing. e^3>20.
    late = (n+1)*Q(15**6+3*15**5+6*15**4,24*20**10)
    check(sum(Q(3**k, factorial(k)) for k in range(9)) > 20 and late < Q(1,10**5),
          "late separation")
    return dict(first_n_equal=n, gap=gap, radius=str(radius),
                inclusion_ceiling_millionths=-(-inclusion*10**6//1),
                scaled_late_difference_lower="0.99999")


def main():
    return {"status": "PASS", "verification": "integer intervals and rational inverse",
            "cases": [certify(*case) for case in CASES]}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
