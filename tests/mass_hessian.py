"""Taylor coefficients of a Wilson bond using exact integer polynomial products.

Complex anti-Hermitian matrices are embedded in real skew matrices, preserving
products and twice the real trace. Multiplying the order-j coefficients by
j! removes all denominators. NumPy object arrays store Python integers.
"""
from math import comb
import json
import numpy as np


def need(ok):
    if not ok:
        raise ArithmeticError("Wilson Hessian check")


def sample(rng,k,kind):
    a = rng.integers(-3,4,(k,k)).astype(object)
    v = a-a.T
    if kind=="so":
        return v
    b = rng.integers(-3,4,(k,k)).astype(object)
    u = b+b.T
    u[0,0] -= np.trace(u)
    if kind=="torus":
        u = np.diag(np.diag(u))
        v = 0*v
    return np.block([[v,-u],[u,v]])


def expand(data):
    # Entry (s,t) is the sum of ordered products in epsilon^s h^t
    # times (s+t)!, truncating separately at s=2 and t=2.
    eye = np.eye(len(data[0][0]),dtype=object)
    table = {(0,0):eye}
    for Z,Y in data:
        e = {(0,0):eye}
        for m in range(1,5):
            for a in range(max(0,m-2),min(m,2)+1):
                b = m-a
                e[a,b] = e.get((a-1,b),eye*0) @ Z + e.get((a,b-1),eye*0) @ Y
        out = {}
        for (i,j),A in table.items():
            for (u,v),B in e.items():
                a,b = i+u,j+v
                if max(a,b)<=2:
                    v0 = comb(a+b,i+j)*(A @ B)
                    out[a,b] = out.get((a,b),0)+v0
        table = out
    return [-int(np.trace(table[k,2])) for k in range(3)]


def dot(a,b):
    return int(np.sum(a*b))


def bracket(a,b):
    return a @ b-b @ a


def trial(rng,k,kind):
    x,y,a,b,u,v = [sample(rng,k,kind) for _ in range(6)]
    d,p,m = x-y,x-y+b-a,b-a
    zero = 0*x
    def calc(i,j):
        return expand([(-x,-i),(a,zero),(y,j),(-b,zero)])
    t0,t1,_ = calc(u,v)
    need(t0==dot(u-v,u-v))
    need(t1==3*dot(u-v,bracket(v,a+b)))
    a0,a1,a2 = calc(v,v)
    need(a0==a1==0)
    J,M,L = [bracket(v,r) for r in (a+b,m,p+m)]
    want = 3*dot(J,J)+dot(M,M)-dot(L,L)
    need(want==a2)
    D,P = bracket(v,d),bracket(v,p)
    need(want==3*dot(J,J)-3*dot(P,P)+2*dot(P,D))
    wrong = 3*dot(J,J)+dot(M,M)-dot(D,D)
    if kind=="torus":
        need(t1==a2==0)
    return [int(t1!=0),int(wrong!=a2)]


def main():
    rng = np.random.default_rng(9543728)
    rows = []
    for kind,k in [("su",2),("su",3),("su",5),("so",5),("torus",3)]:
        z = np.array([trial(rng,k,kind) for _ in range(64)])
        rows.append([kind,k,len(z),int(z[:,0].sum()),int(z[:,1].sum())])
    need(min(r[-1] for r in rows[:-1])>=60)
    print(json.dumps(dict(status="PASS",columns=["family","size","cases",
        "nonzero_linear","opposite_sign_failures"],rows=rows),indent=2))


if __name__=="__main__":
    main()
