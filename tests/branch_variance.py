"""Rational arithmetic for the two-coordinate projective curvature bound.

No Bessel or logarithm library is used. The test concerns inequalities
on full scalar intervals, not a set of sample points.
"""
from fractions import Fraction as F
from math import factorial
import json


def need(ok):
    if not ok:
        raise ArithmeticError("branch comparison")


def circle_bound():
    # J_0(2) and -J'_0(2) are alternating sums at argument two.
    a = [sum(F((-1)**n,factorial(n)**2) for n in range(d))
         for d in (10,11)]
    b = [sum(F((-1)**n,factorial(n)*factorial(n+1)) for n in range(d))
         for d in (10,11)]
    need(0<a[0]<a[1] and a[1]/4<b[0]<b[1])
    cap = 2*(b[1]-a[0]/4)**2+F(17,8)*a[1]**2
    slope = F(807,1000)
    need(cap<F(13,20)<slope**2)
    # Concave polynomial above the absolute Fourier multiplier.
    q = F(443,1000)
    p = (1+slope*q)*(1-F(8,5)*q**4)
    dp = slope*(1-F(8,5)*q**4)-(1+slope*q)*F(32,5)*q**3
    end = F(71,100)
    need(end**2>F(1,2) and dp>0)
    need(p+dp*(end-q)<F(51,40))
    return cap


def entropy_bounds():
    # Upper bound on h(1-z)/z^2 = sum_{n>=0} z^n/(n+2).
    # Use log(1/(1-z)) = 2 atanh(z/(2-z)) for the right endpoints.
    def hi(z):
        v = z/(2-z)
        u = v*v
        h = F(0)
        for n in reversed(range(64)):
            h = F(1,2*n+1)+u*h
        log_hi = 2*v*(h+u**64/(129*(1-u)))
        return (log_hi-z)/(z*z)
    I,R,C = F(10,3),F(2,5),F(141,100)
    # For z<=4/5, bound the positive terms by monotonicity.
    a,b = F(4,5),F(24,25)
    w = hi(a)
    need(w+R*(w-F(1,2))/I<C)
    need(b*b*(hi(b)-F(1,2))<I)
    # For z>=24/25 and F<1, maximize the quadratic in F.
    need(F(1,2)+(I+R-b*b/2)**2/(4*I*b*b)<C and R<C*b*b)
    # The quadratic u+(u-1/2)*(R-z^2*u)/I is decreasing in z at
    # each u>=1/2. For each interval use its left z, and maximize in u.
    stack = [(a,b)]
    leaves = 0
    while stack:
        x,y = stack.pop()
        u = min(hi(y),(I+R+x*x/2)/(2*x*x))
        bound = u+(u-F(1,2))*(R-x*x*u)/I
        if bound<=C:
            leaves += 1
        else:
            need(y-x>F(1,10**6))
            z = (x+y)/2
            stack.extend([(x,z),(z,y)])
    return leaves


def main():
    R,I,V = F(2,5),F(10,3),F(401,10000)
    cap = F(278,1000)
    need(4*R**3/I<cap**2)
    need(F(801,4000)**2>V)
    need((F(51,80)+cap)*F(801,4000)+F(141,100)*V < R*(1-R))
    print(json.dumps({"status":"PASS","curvature_lower":str(V),
                      "radius_squared":str(R),"integral":str(I),
                      "bessel_energy_upper":str(circle_bound()),
                      "middle_intervals":entropy_bounds()},indent=2))


if __name__=="__main__":
    main()
