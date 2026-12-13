"""Rational Fourier certificates for the rank tests.

The coefficients were found by linear optimization with successively refined
contact constraints. No optimization routine is used to check the signs.
"""
from fractions import Fraction as Q
from math import factorial,comb
import json


coef = [38234482056102,-16943084462238,6925166766610,-1717900882041,-435021423335,882505502125,-626843165812,290239397133,-75032938847,-14768090792,27480339400,-11045386432,-2933409487,5693501438,-2189023145,-815353946,895738307,554629283,-1469622417,1274306089,-605927517,145182281]
weighted = [481265557264762,-216786150526624,90789352252014,-24921585343382,-2916690654594,9465032589550,-7058713117161,3340682572156,-884205064976,-160484398513,315557378748,-128678810957,-32867159865,65362811688,-25243482811,-9326548977,10234956362,6434121006,-16920331808,14635814365,-6949927858,1659565186]
packing = [10732162115879360,-472484169164580,-787121465104035,547331289269524,65479853746196,-89231815434604,-7951588053618,18339924860168,1287292689243,-2283297787842,-352767574322,2975755536832,104293786423,-1475241030357,-29637817545,545053424257,8046966523,-172915121906,-2101426685,50599601839,511789720,-13258805184,-111611125,3029112296,20621338,-579787538,-2895801,86322758]
scale = 10**15


def require(ok):
    if not ok:
        raise ArithmeticError("rational certificate")


def laguerre(values):
    # Ascending coefficients of sum c_j L_j(2s).
    return [Q((-2)**i,factorial(i))*sum(comb(j,i)*x for j,x in enumerate(values) if i<=j)
            for i in range(len(values))]


def positive_ray(p):
    # Check (1-t)^d p(t/(1-t)) in Bernstein coordinates on [0,1].
    d = len(p)-1
    active = [([v/comb(d,j) for j,v in enumerate(p)],0)]
    count,deep = 0,0
    while active:
        a,h = active.pop()
        count += 1
        deep = max(deep,h)
        if min(a)>0:
            continue
        require(h<80 and a[0]>0 and a[-1]>0)
        left,right = [a[0]],[a[-1]]
        while len(a)>1:
            a = [(x+y)/2 for x,y in zip(a,a[1:])]
            left.append(a[0])
            right.append(a[-1])
        active.extend([(left,h+1),(right[::-1],h+1)])
    return [count,deep]


def gradient_test():
    c = [Q(i,scale) for i in weighted]
    p,q = laguerre(c),laguerre([(-1)**j*t for j,t in enumerate(c)])
    a = Q(17,50)
    opt = q[0]/2-p[0]
    bound = (1+Q(14143,10000)+Q(25072,10000))**2+9*a/2
    require(Q(14143,10000)**2>2 and Q(25072,10000)**2>Q(44,7))
    gap = Q(243,10**5)
    require(opt*(1-gap/2)**2>gap*bound)
    h = [-x for x in p]
    h[0] += a
    h[1] += 2
    return {"excess":str(opt),"weight":str(a),"cost_cap":str(bound),"gap":str(gap),
            "nodes_depth":[positive_ray(h),positive_ray(q)]}


def packing_test():
    # Multiplication of the two polynomials by the same positive scalar
    # changes neither the sign proof nor the resulting exponent.
    c = [Q(i,10**16) for i in packing]
    p,q = laguerre(c),laguerre([(-1)**j*t for j,t in enumerate(c)])
    b = Q(29,8)
    rate = b*p[0]/q[0]
    h = [-sum(p[i]*comb(i,j)*b**(i-j) for i in range(j,len(c)))
         for j in range(len(c))]
    require(p[0]>0 and q[0]>0 and 3<rate<Q(3627598735,10**9))
    return {"degree":len(c)-1,"rate":str(rate),"threshold":str(b),
            "nodes_depth":[positive_ray(h),positive_ray(q)]}


def main():
    c = [Q(i,scale) for i in coef]
    p = laguerre(c)
    q = laguerre([v*(-1)**j for j,v in enumerate(c)])
    val = q[0]/2-p[0]
    gap = Q(94,100000)
    require(val > Q(423883,10**8) and val*(1-gap/2)**2>9*gap/2)
    print(json.dumps({"status":"PASS","gradient":gradient_test(),
                      "packing":packing_test(),"degree":len(p)-1,"excess":str(val),
                      "unit_norm_excess":str(gap),
                      "nodes_depth":{"minorant":positive_ray([1-p[0]]+[-v for v in p[1:]]),
                                     "fourier":positive_ray(q)}},indent=2))


if __name__=="__main__":
    main()
