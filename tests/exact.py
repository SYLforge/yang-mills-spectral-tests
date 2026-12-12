"""Exact, standard-library checks for the shift and column estimates.

No Monte Carlo data enter this file.  The finite transfer examples are controls,
not simulations of a gauge theory.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path
import json


def need(ok, label):
    if not ok:
        raise ValueError(label)


def col_constants():
    # e^3 > 20; s0 bounds sum_{l>0}(l+1)^2 (1/20)^l.
    e3 = sum(Q(3**j, factorial(j)) for j in range(9))
    need(e3 > 20, "truncated series")
    s0 = (1+Q(1,20))/(1-Q(1,20))**3-1
    r = (s0+Q(1,10))/(1+s0/10)
    rho, z, sk = Q(8,25), Q(4,3), Q(1,40)
    need(r < rho and (1+rho)/(1-rho)<2, "bridge variation")
    c = (z+1/z)/2
    H = (1+c)*(1-rho)/(1-2*rho*c+rho*rho)
    # Sum the two geometric progressions independently.
    H2 = ((1+z)/(1-rho*z)+(1+1/z)/(1-rho/z))/2
    need(H==H2 and z*rho<1, "weighted time profile")
    q = 12*sk*H
    need(q==Q(12495,13072) and q<Q(24,25),"Dobrushin row")
    C = z/(1-Q(24,25))
    B = 4*(1+48*sk)*C*z
    need(C==Q(100,3) and B<400, "cross-ratio prefactor")
    # Check a selection of finite time rows directly (truncated from below).
    # Use z = (1+1/d)^k or a smaller rational power at grid points.
    for k in (1,2,5,9,17,48):
        w = 1+Q(1,4*k)
        need(w**k<=z, "chord grid")
        direct = sum(rho**(abs(j)//k)*w**j for j in range(-9*k,9*k+1))
        need(direct < k*H, "chord comparison")
    return {k:str(v) for k,v in dict(exp3_lower=e3,tail=s0,rho_upper=r,
        profile=H,spatial_row=q,boundary=C,prefactor=B).items()}


def shift_example(t,u,J,P,m):
    # u is a finite-order phase represented by its two Cartesian coordinates.
    R = range(len(t))
    need(all(a*a+b*b==1 for a,b in u),"unitarity")
    def dist(i,j):
        return (u[i][0]-u[j][0])**2 + (u[i][1]-u[j][1])**2
    Z = sum(e**P for e in t)
    p = [Q(e**P,Z) for e in t]
    v = [2-2*a for a,b in u]
    d = sum(p[i]*v[i] for i in R)/4
    V = [[sum(J[l][i]*J[l][j] for l in R) for j in R] for i in R]
    G = Q(sum(V[i][j]**2 * t[i]**(P-4*m) for i,j in product(R,repeat=2)), Z)
    hs4 = Q(sum(V[i][j]**2*(t[i]*t[j])**(P//2-2*m)
                for i,j in product(R,repeat=2)),Z)
    need(hs4<=G,'Schatten estimate')
    A,B,K=[],[],[]
    for n in range(P//2+1):
        w = [[Q(J[i][j]**2 * t[i]**n * t[j]**(P-2*m-n), Z) for j in R] for i in R]
        def total(f):
            return sum(w[i][j]*f(i,j) for i,j in product(R,repeat=2))
        A.append(total(lambda i,j:v[i]))
        B.append(total(lambda i,j:v[j]))
        K.append(total(dist))
        need((K[-1]-A[-1]-B[-1])**2<=4*A[-1]*B[-1],"triangle")
    need(max(A[0],B[-1])**2<=16*G and max(B[0],A[-1])**2<=16*G*d,"endpoints")
    for col in (A,B,K):
        for n in range(1,P//2):
            need(col[n]**2<=col[n-1]*col[n+1],"log convexity")
    for n in range(P//2+1):
        need(A[n]**P <= 4**P * G**(P//2) * d**n,"row endpoint interpolation")
        need(B[n]**P <= 4**P * G**(P//2) * d**(P//2-n),"column endpoint interpolation")
    for n in range(1,P//4+1):
        need(K[n]**P <= 16**P * G**(P//2) * d**n,"shift estimate")
    return P//4


def finite_spectral():
    tests=0
    for t in [(8,7,3,0),(8,8,1,1),(9,2,2,0),(1,0,0,0),(3,3,3,3)]:
        phases=((1,0),(0,1),(-1,0),(0,-1))
        for U in [phases,((1,0),)*4,((1,0),(-1,0),(-1,0),(1,0))]:
            for P,m in ((12,2),(16,3),(28,4),(36,5)):
                for J in [((3,-2,1,8),(1,3,3,7),(-4,1,3,1),(7,7,0,2)),
                          ((0,1,0,0),(0,0,1,0),(0,0,0,1),(0,0,0,0)),
                          ((0,0,0,0),)*4]:
                    tests+=shift_example(t,U,J,P,m)
    # Two states, swap symmetry, T=diag(1,r) in the symmetry basis.
    # The finite-rate loss cannot be improved in the exponential scale.
    for r in (Q(1,2),Q(9,10),Q(99,100)):
        for P in (8,16,32,64):
            d=r**P/(1+r**P)
            need(d/(1-d)==r**P and r**P/2<=d<=r**P,'sharp exponent')
            for n in range(1,P//4+1):
                k=4*r**n/(1+r**P)
                need(k>=2*r**n,'directed near-ground transition')
    return tests


def kernel_geometry():
    # Half-period kernel, independent of commutation logic in shift_example.
    T=((9,2,1,2),(2,9,2,1),(1,2,9,2),(2,1,2,9))
    R=range(4)
    def mm(a,b):
        return [[sum(a[i][k]*b[k][j] for k in R) for j in R] for i in R]
    def shift(a,z):
        return [[a[i][(j+z)%4] for j in R] for i in R]
    def dot(a,b):
        return sum(a[i][j]*b[i][j] for i,j in product(R,repeat=2))
    def tr(a):
        return sum(a[i][i] for i in R)
    def pt(f):
        return [[f(i,j) for j in R] for i in R]
    W=T
    count=0
    for half in range(1,10):
        T2=mm(W,W)
        Z=tr(T2)
        need(Z==dot(W,W),'gluing')
        for z in (0,1,2,3):
            V=shift(W,z)
            Zz=tr(shift(T2,z))
            need(Zz==dot(W,V) and dot(V,V)==Z,'shift gluing')
            d=Q(Z-Zz,2*Z)
            ratio=Q(sum((W[i][j]-V[i][j])**2 for i,j in product(R,repeat=2)),
                    sum((W[i][j]+V[i][j])**2 for i,j in product(R,repeat=2)))
            need(ratio==d/(1-d),'conditional sign identity')
            for u in [Q(i,8) for i in range(9)]:
                # Endpoints joined by a non-geodesic, positive kernel path.
                H=pt(lambda i,j:(1-u)*W[i][j]+u*V[i][j]+u*(1-u)*(i+2*j+1))
                Hp=pt(lambda i,j:V[i][j]-W[i][j]+(1-2*u)*(i+2*j+1))
                G=dot(H,H)
                var=dot(Hp,Hp)/G-(dot(Hp,H)/G)**2
                need(var>=0,'reflected seam metric')
                count+=1
        W=mm(T,W)
    return count


def main():
    return dict(status='PASS',scope='rational constants and finite transfer controls',
                columns=col_constants(), shift_inequalities=finite_spectral(),
                kernel_metrics=kernel_geometry(), weak_isotropic_input_proved=False)


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
