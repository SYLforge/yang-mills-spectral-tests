"""Independent numerical check using sections, covariant differences and unitary links.

The triangular_spin interval program instead uses a scalar density and
its derivatives. Here no truncated Gram series enters the field values.
"""
import math
import numpy as np
import json
from fractions import Fraction as Q
from math import comb


def require(ok):
    if not ok:
        raise ArithmeticError("Landau check")


def field(x,y,k,a=0.,b=0.):
    U = math.sqrt(4*math.pi*k/math.sqrt(3))
    d = 2*math.pi/U
    z = np.zeros((3,k)+x.shape,complex)
    for n in range(-4*k,6*k+1):
        h = x-d*n
        bare = np.exp(-.5*h*h+1j*(math.pi*n*n/(2*k)-d*n*y))
        z[0,n%k] += bare
        z[1,n%k] += bare*(2*h/U)
        z[2,n%k] += bare*((4*h*h-2)/(U*U))
    z *= math.sqrt(d/math.sqrt(math.pi))
    dm = np.zeros_like(x,dtype=complex)
    dd = np.zeros_like(dm)
    for p,q in [(1,0),(0,1),(1,-1),(-1,0),(0,-1),(-1,1)]:
        c = (-1.)**(k*p*q)*np.exp(-U*U/4+1j*(U*(p+q/2)*x-k*d*q*y))
        t = 1j*(p+q/2)-math.sqrt(3)*q/2
        dm += t*c
        dd += t*t*c
    v = z[0]+a*dm*z[1]+b*dd*z[2]
    return v/np.sqrt(np.sum(abs(v)**2,axis=0)),z[0]


def su2(z):
    a,b = z
    return np.stack([a,b,-b.conj(),a.conj()],axis=-1).reshape(a.shape+(2,2))


def verify(k):
    M = 96
    u,v = (np.indices((M,M))+.25)/M
    U = math.sqrt(4*math.pi*k/math.sqrt(3))
    A = 2*math.pi*k/U
    x,y = A*u,U*(v+u/2)
    _,f = field(x,y,k)
    rho = np.sum(abs(f)**2,axis=0)
    expected = np.zeros_like(rho,dtype=complex)
    for i in range(-6,7):
        for j in range(-6,7):
            expected += (-1.)**(k*i*j)*np.exp(-U*U/4*(i*i+i*j+j*j)+
                                        1j*(U*(i+j/2)*x-A*j*y))
    err = float(abs(expected-rho).max())
    require(err<2e-13 and abs(rho.mean()-1)<2e-13)
    if k==1:
        return [k,err,float((rho**2).mean())]
    prog = []
    for a,b in ([(0.,0.),(.363,-.118)] if k==2 else [(0.,0.)]):
        z,_ = field(x,y,k,a,b)
        Z,_ = field(x+A,y+U/2,k,a,b)
        e = float(abs(Z-z*np.exp(-1j*(A*y+math.pi*k/2))).max())
        require(e<1e-12)
        costs = []
        for j in range(3,9):
            h = 2.**(-j)
            dx = field(x+h,y,k,a,b)[0]-z
            dy = field(x,y+h,k,a,b)[0]*np.exp(1j*h*x)-z
            raw = np.sum(abs(dx)**2+abs(dy)**2,axis=0)
            if k==2:
                alt = np.sum(abs(su2(dx))**2+abs(su2(dy))**2,axis=(-2,-1))/2
                require(abs(raw-alt).max()<1e-13)
            costs.append(float(raw.mean()/h**2))
        interp = [(4*y-x)/3 for x,y in zip(costs,costs[1:])]
        ext = (16*interp[-1]-interp[-2])/15
        if k==2:
            require(abs(ext-1-(.013640328122 if a else .014705040024))<1.e-9)
        prog.append({"parameters":[a,b],"period_error":e,"cost":costs,"extrapolate":ext})
    return [k,err,float((rho**2).mean()),prog]


def ordering():
    # Coefficients of (1-H/Q)^l in the basis Q^{-j} H(H-2)...(H-2j+2).
    count = 0
    for q in [6,12,40,61]:
        v = [Q(1)]
        for num in range(min(24,q)+1):
            require(all(abs(c)<=comb(num,j) for j,c in enumerate(v)))
            for h in range(0,2*q+1,2):
                b = Q(1)
                a = Q(0)
                for j,c in enumerate(v):
                    a += c*b
                    b *= Q(h-2*j,q)
                require(a==(1-Q(h,q))**num)
                count += 1
            v = [(1-Q(2*j,q))*c-(v[j-1] if j else 0) for j,c in enumerate(v+[Q(0)])]
    return count


def main():
    rows = [verify(k) for k in [1,2,3,4]]
    print(json.dumps({"status":"PASS","normal_order_tests":ordering(),
                      "columns":["k","density_error","mean_rho_square","unit_trials"],
                      "steps":"2^-3 to 2^-8","rows":rows},indent=2,allow_nan=False))


if __name__=="__main__":
    main()
