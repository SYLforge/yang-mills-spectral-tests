"""Small direct interval elimination, independent of the Toeplitz proposal.

Checks the first two rows of each model in the paper. Python-flint 0.9.
No calls to the integer predictor code or lag generator of log_rank.py.
"""
import json
from flint import arb, ctx


def check(ok):
    if not ok:
        raise ArithmeticError("direct verification")


def entry(label, height, index):
    x = arb.pi()*index
    radius = (x*x+height*height).sqrt()
    if label == "energy":
        # Sum signs of products of spacetime Hessian entries in the
        # Wick contraction of the canonical energy density.
        u, v = height/radius, x/radius
        time = 1-4*u*u
        space = 1-4*v*v
        off = 4*u*v
        return (time*time+space*space+2-2*off*off)/(12*radius**8)
    if label == "massive":
        m = arb("0.65")
        return ((1+m*radius)/(radius**3*(m*radius).exp()))/((1+m)/m.exp())
    return radius**-2


def solve(vals, z):
    n = len(vals)
    A = [[vals[abs(i-j)] + (z if i==j else 0) for j in range(n)] for i in range(n)]
    signs, ldet = 0, arb(0)
    for j in range(n):
        p = A[j][j]
        check(p>0 or p<0)
        signs += int(p>0)
        ldet += (abs(p)*n).log()
        for k in range(j+1,n):
            q = A[k][j]/p
            for h in range(j+1,n):
                A[k][h] -= q*A[j][h]
    return signs, ldet/(n*arb(n).log())


def verify():
    ctx.prec = 400
    results = []
    for n in (16,64):
        T = arb(n).log()+1
        for j, label in enumerate(("massless","energy","massive")):
            a = [entry(label,T,m)-entry(label,T+1,m) for m in range(n)]
            count = solve(a, -arb(1)/n)[0]
            lowered = solve(a,-arb(1)/(36*n*T**8))[0]
            rank,d = solve(a,arb(1)/n)
            check(rank==n and lowered==n and count==(19 if n==64 and j==0 else 0))
            index = j+(3 if n==64 else 0)
            target = ["0.12176243392161","0.00011918459019010","0.024777182977307",
                      "0.11563443998625","0.000023238580412540","0.012416140933618"][index]
            check(abs(d-arb(target))<arb("1e-13"))
            results.append([n,label,count,lowered,d.str(16)])
    return {"status":"PASS","checks":results}


if __name__ == "__main__":
    print(json.dumps(verify(),indent=2))
