"""Floating checks of the Jacobian, residual one-form and gauge conventions.

The small smooth examples use a Fourier iteration. Existence in the
manuscript is by a compact fixed point, with a different truncation.
"""
import numpy as np
import json


def require(ok):
    if not ok:
        raise ArithmeticError("flux coordinates")


def rms(a):
    return np.sqrt(np.mean(abs(a)**2))


def geometry(n,k,eps,cut):
    L = np.sqrt(2*np.pi*k)
    d = 2*np.pi/L
    x,y = np.indices((n,n))*L/n
    u,v = x*d,y*d
    kx = (np.fft.fftfreq(n)*n*d)[:,None]
    ky = kx.T

    def der(t,w):
        return np.fft.ifft2((1j*w)*np.fft.fft2(t)).real

    def div_inverse(f):
        r = kx*kx+ky*ky
        r[0,0] = 1
        h = -np.fft.fft2(f)/r
        return np.fft.ifft2(1j*kx*h).real,np.fft.ifft2(1j*ky*h).real

    def grad(a,b):
        return der(a,kx),der(a,ky),der(b,kx),der(b,ky)

    b = eps*(np.cos(u-v)+.5*np.sin(2*u+v)+.15*np.cos(3*v))
    # Smooth multiplicative perturbation gives a nonzero residual.
    weight = 1-cut*(.5+.25*np.sin(u)+.25*np.cos(v))
    det = np.zeros_like(b)
    for it in range(24):
        p,q = div_inverse(b-det)
        a,c = weight*p,weight*q
        ax,ay,cx,cy = grad(a,c)
        det = ax*cy-ay*cx
    jac = 1+ax+cy+det
    h,j = p-a,q-c
    balance = rms(1+b-jac-der(h,kx)-der(j,ky))
    require(jac.min()>.65 and abs(jac.mean()-1)<1e-12 and balance<1e-11)
    require((cut==0) == (rms(1+b-jac)<1e-10))

    # The pullback of x dy is x dy + a dy - c dx + a dc + d(x c).
    # We drop the last exact differential for the periodic curl check.
    gx = -c+a*cx-j
    gy = a+a*cy+h
    curl_error = rms(der(gy,kx)-der(gx,ky)-b)
    require(curl_error<1e-11)

    # Include a smooth gauge in A and its negative in the phase of v.
    # The test section below is periodic in the selected chart.
    chi = .17*np.cos(u-2*v)
    field = np.exp(-1j*chi)*np.exp(1j*d*((x+a)+2*(y+c)))
    axx = (x+a)*cx-j+der(chi,kx)
    ayy = (x+a)*(1+cy)+h+der(chi,ky)
    Dx = np.fft.ifft2(1j*kx*np.fft.fft2(field))+1j*axx*field
    Dy = np.fft.ifft2(1j*ky*np.fft.fft2(field))+1j*ayy*field
    U,V = 1j*d*field,1j*(2*d+x+a)*field
    dx,dy = Dx+1j*j*field,Dy-1j*h*field
    err = max(rms(dx-(1+ax)*U-cx*V),rms(dy-ay*U-(1+cy)*V))
    inv = rms(((1+cy)*dx-cx*dy-1j*((1+ax)*dy-ay*dx))/jac-(U-1j*V))
    require(max(err,inv)<1e-10)
    return [k,eps,cut,float(jac.min()),float(rms(1+b-jac)),
            float(max(balance,curl_error)),float(max(err,inv))]


def main():
    rows = [geometry(128,k,t,c) for k in [1,4,16] for t in [.12,.04,.01]
            for c in [0.,.25]]
    print(json.dumps({"status":"PASS","mesh":128,
                      "columns":["flux","epsilon","weight_shift","least_jacobian",
                                 "curl_residual","curvature_check","gauge_check"],
                      "rows":rows},indent=2,allow_nan=False))


if __name__=="__main__":
    main()
