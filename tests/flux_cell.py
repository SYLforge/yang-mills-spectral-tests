"""Direct floating evaluation of a triangular magnetic trial.

The section values come from Landau-gauge Gaussian series, not from
the Gram recurrence. Periodic scalar corrections are differentiated by
FFT. The reported ratios are diagnostics, not rigorous finite-k bounds.
"""
from itertools import product
from math import exp,pi,sqrt,factorial
import numpy as np
import json


def check(ok):
    if not ok:
        raise ArithmeticError("triangular magnetic trial")


def setup(k,N):
    Q = 4*pi*k/sqrt(3)
    u = sqrt(Q)
    a = 2*pi/u
    # One cell of the scalar density. The vector can change by a
    # unitary mixing of its components across this smaller cell.
    tx,ty = (np.indices((N,N))+.25)/N
    x,y = a*tx,a*(tx-2*ty)/sqrt(3)
    order = max(2,int(Q/10))
    coeff = np.zeros(order+1)
    for j in reversed(range(order+1)):
        coeff[j] = ((-1)**j-(2*(j+1)*coeff[j+1] if j<order else 0))/Q

    # Powers of the lowering symbol divided by Q on shortest modes.
    scalars = np.zeros((order+2,N,N),dtype=complex)
    r = np.zeros_like(tx)
    for i,j in product(range(-5,6),repeat=2):
        b = i*i+i*j+j*j
        if not b:
            continue
        c = (-1)**(k*i*j%2)*np.exp(-Q*b/4+2j*pi*(i*tx+j*ty))
        r += c.real
        if b==1:
            d = (-j*sqrt(3)/2+1j*(i+j/2))/u
            for m in range(order+2):
                scalars[m] += c*d**m
    g = scalars[0].real
    # F, inverse correction U, first-order response D.
    vec = np.zeros((3,k,N,N),dtype=complex)
    K = int((11+2*sqrt(order))/a)+4
    for j in range(-K,K+1):
        h = x-j*a
        z = sqrt(a/sqrt(pi))*np.exp(-h*h/2+1j*(pi*j*j/(2*k)-j*a*y))
        vec[0,j%k] += z
        prev,cur = 0,1
        for n in range(order+1):
            vec[1,j%k] += z*cur*coeff[n]*scalars[n]
            vec[2,j%k] += z*cur*(-1)**n*scalars[n+1]
            prev,cur = cur,2*h*cur-2*n*prev

    f,V,D = vec
    def dot(a,b):
        return np.sum(a.conj()*b,axis=0)

    S = 6*exp(-Q/2)
    fm = sum(factorial(j)*(2/Q)**j/Q for j in range(order+1))
    check(abs(fm-coeff[0])<1.e-14 and abs(dot(f,f)-1-r).max()<2.e-13)
    # Direct sum for the Poisson comparison. k<=16.
    p = exp(-Q/2)
    F = 0.
    for j in range(1,400):
        p *= (Q/2)/j
        F += p/(2*j)
    i,j = np.fft.fftfreq(N)[:,None]*N,np.fft.fftfreq(N)[None,:]*N
    dx = u*(-j*sqrt(3)/2+1j*(i+j/2))
    q = Q*(i*i+i*j+j*j)
    lower = lambda z:np.fft.ifft2(dx*np.fft.fft2(z))
    positive = lambda z:np.fft.ifft2(q*np.fft.fft2(z)).real
    curv = .25*np.mean(positive(np.log1p(r))**2)
    pieces = dot(f,V),dot(V,V).real,dot(f,D),dot(V,D),dot(D,D).real
    del f,V,D,vec

    def evaluate(x,e,c=1.):
        t = x*Q
        # With finite order use the truncated response in the trial.
        def den(f):
            return 2/c*(1+2*e*x)**2+4*t*f+8*e*x*x

        H = den(fm)
        r0 = 2/c*(1+2*e*x)/H
        w0 = -4*e*x/H
        alpha = 4*t*fm/H
        beta = 2*x*(e*r0-w0)
        check(abs(alpha+beta+r0-1)<1.e-12)
        v1,v2,d1,d2,d3 = pieces
        b = 2*t/H
        # M=|u|^2, K=|f-bU|^2. Evaluate M-K before adding one.
        K = 1+r-2*b*v1.real+b*b*v2
        check(K.min()>.5)
        diff = -(alpha+beta)*r+2*b*v1.real-b*b*v2
        d = .5*np.log1p(diff/K)
        residual = d+.5*beta*g
        aphase = alpha/(alpha+beta)
        field = positive(-.5*beta*g+(1-aphase)*residual)
        if e==0:
            check(abs(field).max()==0)
        l = aphase*lower(residual)
        energy = b*b*d3-2*b*(l.conj()*(d1-b*d2)).real+abs(l)**2*K
        kin = np.mean(np.exp(2*d)*energy)/t
        amp = .5*c*np.mean((r0*r)**2)
        mag = .5*np.mean((field/t+e*r0*r)**2)/e if e else 0.
        check(kin>=0)
        ans = (kin+amp+mag)*den(F)/S
        return [float(z) for z in [ans,kin/(kin+amp+mag),amp/(kin+amp+mag)]]

    return evaluate,float(curv/(Q*Q*S/4)),order


def main():
    rows = []
    for k in [2,3,4,6,8,12,16]:
        a,ca,m = setup(k,36)
        b,cb,_ = setup(k,64)
        tests = []
        for x,e in [(1.e-8,1.),(.1,1.),(1.,0.),(1.,1.),(10.,1.),
                    (1.e7,1.e-7),(1.e7,1.),(1.e7,0.)]:
            aa,bb = a(x,e),b(x,e)
            err = max(abs(z-w) for z,w in zip(aa,bb))
            check(err<1.e-6 and abs(ca-cb)<1.e-6)
            tests.append([x,e,*bb,err])
        rows.append({"k":k,"degree":m,"curvature_ratio":cb,"trials":tests})
    print(json.dumps({"status":"PASS","c":1,"meshes":[36,64],
                      "columns":["t_over_Q","ell","energy_ratio",
                                 "kinetic_share","length_share","grid_difference"],
                      "rows":rows},indent=2,allow_nan=False))


if __name__=="__main__":
    main()
