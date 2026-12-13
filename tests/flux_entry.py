"""Numerical check of the scalar elliptic correction on a triangular torus.

Uses a Fourier iteration with a separated mean and verifies the
original residual. This is a diagnostic of an explicit trial, not a
solution of the bulk minimization problem.
"""
from itertools import product
from math import pi,sqrt,exp
import json
import numpy as np


def need(ok):
    if not ok:
        raise ArithmeticError("nonlinear deformation check")


def test(N,k):
    Q = 4*pi*k/sqrt(3)
    i,j = [t*N for t in (np.fft.fftfreq(N)[:,None],np.fft.fftfreq(N)[None,:])]
    q = Q*(i*i+i*j+j*j)
    r = np.zeros((N,N),dtype=complex)
    for h,l in product(range(-6,7),repeat=2):
        if h or l:
            r[h,l] = N*N*(-1)**(k*h*l%2)*exp(-Q*(h*h+h*l+l*l)/4)

    def inverse(u):
        return np.fft.ifft2(u).real

    def positive(u):
        return inverse(np.fft.fft2(u)*q)

    def grad2(u):
        p = np.fft.fft2(u)
        return Q*(inverse(1j*(i+j/2)*p)**2+inverse(-1j*sqrt(3)/2*j*p)**2)

    # Evaluate the log-Laplacian with spectral derivatives of the
    # density, not of its logarithm, to avoid high-frequency subtraction.
    rho = 1+inverse(r)
    B = 1-.5*(inverse(q*r)/rho+grad2(rho)/rho**2)
    need(abs(B.mean()-1)<1.e-11 and B.min()>-1.e-10)
    g,lam,alpha = 2.,1.,2.
    d = lam-1/g
    base = d/2*(B**2).mean()
    leading = d*(1+g*lam)/4*grad2(B).mean()
    if k==2:
        need(abs(grad2(B).mean()-2*(B**3).mean())<1.e-9)
        need(abs((B**2).mean()-1-.21458602008026494)<2.e-13)

    out = []
    for R in (1.05,1.25,2.,4.,8.,32.,128.,512.,2048.,8192.):
        v = np.zeros_like(B)
        for steps in range(90):
            p = np.exp(-2*v)
            p = p/p.mean()
            u = inverse(np.fft.fft2(B-1+(R-1)*(p-1+2*v))/(alpha*q+2*(R-1)))
            u -= u.mean()
            change = abs(u-v).max()
            v = u
            if change<3.e-16:
                break
        need(change<1.e-13)
        p = np.exp(-2*v)
        p *= (1-1/R)/p.mean()
        Y = -.5*np.log(p)
        new = B-alpha*positive(v)
        defect = abs(new-R*(1-p)).max()
        need(defect<2.e-9 and Y.min()>=-1.e-12 and abs(new.mean()-1)<1.e-12)
        mixed = (new*(B-new)).mean()
        check = 2*alpha*R*(p*grad2(v)).mean()
        T = R/g
        raw = (T*(alpha-1)**2*(p*grad2(v)).mean()
               +g/2*((T*(p-1)+new/g)**2).mean()+d/2*(new*new).mean())
        gain = d/2*((B-new)**2).mean()+(d-(alpha-1)**2/(2*g*alpha))*mixed
        need(abs(mixed-check)<1.e-10 and abs(raw-base+gain)<1.e-10)
        need(raw<base and raw>=d/2-1.e-13)
        out.append([R,float(raw),float(R*gain/leading),float(defect),steps+1])
    need(abs(out[-1][2]-1)<.01)
    return {"k":k,"limit":float(base),"first_gain":float(leading),"cases":out}


def main():
    series = []
    for k in [2,3,4]:
        a,b = test(48,k),test(96,k)
        err = max(abs(x[1]-y[1]) for x,y in zip(a["cases"],b["cases"]))
        need(err<1.e-11)
        b["energy_mesh_difference"] = err
        series.append(b)
    print(json.dumps({"status":"PASS","g":2,"lambda":1,"a":1,"meshes":[48,96],
                      "columns":["inverse_induction","scaled_energy",
                                 "gain_over_linear","max_residual","iterations"],
                      "series":series},indent=2,allow_nan=False))


if __name__=="__main__":
    main()
