"""Finite-step bias of paired samples in a Dirichlet Gaussian field.

Each replica starts from the same exact stationary sample. The simulation
of the SU(2) layer is separate. This script computes the massless comparison.
"""
from math import pi,sin,cos,acos
from itertools import product
import json
import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("colored update control")


def response(R,k,m,h):
    r = sum(cos(pi*j/(2*(R+1))) for j in k)/3
    t = acos(r)
    a = r*cos((2*m+.5)*t)
    b = r*cos((2*m+1)*t)
    return 1-a*a*b**(2*h-2)


def independent(R,k,m,h):
    r = sum(cos(pi*j/(2*(R+1))) for j in k)/3
    Q = np.array([[1.,-r],[-r,1.]])
    F = np.array([[0.,r],[0.,1.]])
    G = F[::-1,::-1]
    C = np.linalg.matrix_power((2*G-np.eye(2))@(2*F-np.eye(2)),m) @ G @ F
    u = np.linalg.matrix_power(C,h).T @ np.ones(2)
    return 1-(1-r)*float(u @ np.linalg.solve(Q,u))/2


def dense(R):
    b = 2*R+1
    v = np.indices((b,b,b)).reshape(3,-1).T
    C = (np.abs(v[None,:,:]-v[:,None,:]).sum(axis=2)==1)/6
    K = np.eye(b**3)
    Q = 6*(K-C)
    inv = np.linalg.inv(Q)
    F,G = [np.where((v.sum(axis=1)%2==x)[:,None],C,K) for x in (0,1)]
    err = 0.
    count = 0
    for k in product(range(1,b+1),repeat=3):
        f = np.prod(np.sin(pi*(1+v)*np.array(k)/(2*(R+1))),axis=1)
        for m in (0,1,3,4):
            B = np.linalg.matrix_power((2*G-K)@(2*F-K),m) @ G @ F
            for h in (1,4,8):
                u = np.linalg.matrix_power(B,h).T @ f
                a = 1-float(u@inv@u)/float(f@inv@f)
                err = max(err,abs(a-response(R,k,m,h)))
                count += 1
    return count,err


def main():
    cases,err = dense(1)
    count = 0
    for r in (2,3,5,10,16,32,64,128):
        for k in [(1,1,1),(1,1,2),(2,1,2),(2*r,2*r+1,2*r+1)]:
            for m,h in product((0,2,4,6,9),(1,4,8,16,48,96)):
                err = max(err,abs(response(r,k,m,h)-independent(r,k,m,h)))
                count += 1
    require(err<2.e-10)
    rows = []
    for r,m in [(5,4),(10,4),(16,6)]:
        for h in (8,10,48,64,96):
            rows.append([r,m,h,response(r,(1,1,1),m,h),response(r,(1,1,2),m,h)])
    require(.73986<rows[0][-1]<.73987<.9997<rows[2][-1])
    print(json.dumps(dict(status="PASS",dense=cases,pairs=count,max_error=err,
                    columns=["R","micro_sweeps","cycles","first","second"],rows=rows),indent=2))


if __name__=="__main__":
    main()
