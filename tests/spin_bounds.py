"""Bounds for ordered O(N) spins. Python 3.12, standard library only.

Every input used for a proof is rational. The Green integral, the complete
coupling intervals and the tail of the harmonic expansion are all checked.
"""
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import comb, factorial, isqrt

# Dimension, spin components, lower coupling, v_0, v_1, z, t.
# The last two columns enter the inverse-Laplacian and gradient tests.
TABLE = """
3  2   .4758  -.102517 .142795 .0308058 .1013762
3  3   .7255  -.146090 .154418 .0308630 .0876730
3  4   .9771  -.159463 .151008 .0279450 .0753904
3 10  2.4927  -.016364 .013178 .0014751 .0108941
4  2  .30363  -.058316 .095852 .0172906 .0514611
4  3  .45755  -.086967 .107608 .0195436 .0513530
4  4   .6119  -.102771 .113304 .0205271 .0506499
4 10  1.5407  -.117395 .108480 .0186591 .0419008
5  2  .22898  -.040051 .069915 .0108481 .0309526
5  3   .3442  -.059707 .078315 .0125680 .0321457
5  4  .45956  -.071010 .082892 .0135417 .0327191
5 10  1.1528  -.090123 .087921 .0146551 .0319854
"""

WATSON = {3: Q(".50546203"), 4: Q(".30986679"), 5: Q(".23126164")}
GAP = Q(1, 200000)
CUTOFF = 12


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def multiply(a, b):
    out = [Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out


def green_checks():
    """Integrate the exponential representation, using only upper bounds."""
    def atan(q, count):
        return sum(Q((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(count))

    pi = Q("3.1415926535")
    require(pi < 16*atan(5,10)-4*atan(239,3), "Machin")
    T, J, degree = 24, 12, 800
    base = [comb(2*j,j) for j in range(degree+1)]
    moments = base
    b = [Q(comb(2*j,j)*factorial(2*j),32**j*factorial(j)) for j in range(J+1)]
    b[-1] *= 2
    require(sum(c/T**k for k,c in enumerate(b))**2 <= 2*pi*T, "tail base")
    power = b
    denominator = factorial(degree+1)
    verified = {}
    for d in range(2,6):
        power = multiply(power,b)
        nxt = []
        for i in range(degree+1):
            acc, choose = 0, 1
            for j in range(i+1):
                acc += choose*base[j]*moments[i-j]
                choose = choose*(i-j)//(j+1)
            nxt.append(acc)
        moments = nxt
        if d == 2:
            continue
        factor = denominator
        on_compact = 0
        for j,v in enumerate(moments):
            on_compact += T*factor*v
            if j < degree:
                require(factor*T % (2*(j+2)) == 0, "integral scaling")
                factor = -factor*T//(2*(j+2))
        body = Q(on_compact,denominator)
        r = (2*pi*T)**d
        grid = 10**15
        lower = Q(isqrt((r.numerator*grid**2)//r.denominator), grid)
        require(0 < lower and lower**2 <= r, "root")
        tail = sum(coef*T*2/(T**j*(2*j+d-2)) for j,coef in enumerate(power))/lower
        err = (2**d-1)*Q(1,sum(Q(1,factorial(j)) for j in range(9)))**T
        upper = body + tail + err
        require(0 < body < upper < WATSON[d], "Green integral")
        verified[d] = str(Q((upper*10**10).__ceil__(),10**10))
    return verified


def cases():
    for line in TABLE.strip().splitlines():
        d,n,*cols = line.split()
        yield (int(d),int(n),*map(Q,cols))


def weights(d,N,a,b,z,t,K0,K1):
    """Upper coefficients of 1, g, h, D00, D01, D11 for a coupling interval.

    Here g,h are the first two derivatives divided by the harmonic eigenvalue.
    The interval choices use g,h >= 0 in every mode.
    """
    D = 2*d
    return (
        -1-D*t*(1-2*a)+2*D*(z+t*b)
            -z*z*(D**2-Q(D*(D-1),N*N)-2*D/K0),
        D*(t*(1-2*a)-z*z*(N-1)/K1),
        -2*D*(z+t*b)-D*z*z*(1-2*D+Q(2*(D-1),N)+2*N/K1),
        WATSON[d]/2+t*(1-a)**2,
        -2*(z+t*b*(1-a)),
        D*z*z+t*b*b,
    )


@lru_cache(None)
def ratios(N,K):
    """Enclose all needed a_(n+1)/a_n at one rational K."""
    grid = 10**18
    lo, hi = Q(0), K/(2*(CUTOFF+15)+N)
    out = {}
    for j in range(CUTOFF+14,-1,-1):
        lo, hi = K/(2*j+N+K*hi), K/(2*j+N+K*lo)
        if j < CUTOFF:
            out[j] = (Q((lo*grid).__floor__(),grid), Q((hi*grid).__ceil__(),grid))
    return out


def score(N,n,A,B,w):
    """Every expression is an upper bound after multiplying by its sign."""
    c0,cg,ch,c00,c01,c11 = w
    require(cg > 0 and ch < 0 and c00 > 0 and c01 < 0 and c11 > 0, "signs")
    L = n*(n+N-2)
    lo,hi = ratios(N,A)[n][0],ratios(N,B)[n][1]
    require(0 < lo <= hi, "ratios")
    g0,g1 = n/B+lo, n/A+hi
    h0 = max(Q(0),1+L/B**2-(N-1)*g1/A)
    r0 = max(Q(0),1/(hi*(hi+(2*n+N-2)/A))-1)
    r1 = 1/(lo*(lo+(2*n+N-2)/B))-1
    require(r0 <= r1, "reciprocal product")
    d00 = (N-2)/A+(g1+(N-2)/A)*r1
    d01 = (N-1)*(1+g0)/B+L*r0/B**2
    d11 = (2*(N-1)*(1+g1)/A + L*g1*r1/A**2
           - (N**2-1)*g0/B**2 + (N+2)*L/A**3)
    return c0+cg*g1+ch*h0+c00*d00+c01*d01+c11*d11


def tail(N,A,B,w,n):
    # A polynomial of degree two in n. Use delta < 2/(2n+N-2).
    c0,cg,ch,c00,c01,c11 = w
    L = n*(n+N-2)
    g1 = n/A+B/(2*CUTOFF+N)
    h0 = 1+L/B**2-(N-1)*g1/A
    d00 = N/A
    d01 = (N-1)*(1+n/B)/B
    d11 = 2*(N-1)*(1+g1)/A+2*n*g1/A**2+(N+2)*L/A**3
    return c0+cg*g1+ch*h0+c00*d00+c01*d01+c11*d11


def verify(case):
    d,N,K,a,b,z,t = case
    upper = N*WATSON[d]/2+Q(1,10000)
    require(N*WATSON[d]/(2*upper) <= 1-GAP, "large K")
    require(0<K<upper and t>0 and z>0, "domain")
    w = weights(d,N,a,b,z,t,K,upper)
    require(w[1]>0 and w[2]<0 and w[3]>0 and w[4]<0 and w[5]>0, "tail signs")
    p,q,r = [tail(N,K,upper,w,CUTOFF+j) for j in range(3)]
    require(p <= -GAP and q <= p and r-q <= q-p, "high harmonics")
    active = [(K,upper,0)]
    count,depth = 0,0
    worst = p
    while active:
        lo,hi,level = active.pop()
        require(level<=30,"depth")
        w = weights(d,N,a,b,z,t,lo,hi)
        value = max(score(N,n,lo,hi,w) for n in range(CUTOFF))
        if value <= -GAP:
            count += 1
            depth = max(depth,level)
            worst = max(worst,value)
        else:
            mid = (lo+hi)/2
            active.extend(((lo,mid,level+1),(mid,hi,level+1)))
    return dict(d=d,N=N,K=str(K),end=str(upper),intervals=count,depth=depth,
                positive_margin_floor_1e9=(-worst*10**9).__floor__())


if __name__ == "__main__":
    green = green_checks()
    results = [verify(case) for case in cases()]
    require(len(results)==12, "table size")
    print(json.dumps(dict(status="PASS", green=green, gap=str(GAP),
                          first_tail=CUTOFF,cases=results),indent=2))
