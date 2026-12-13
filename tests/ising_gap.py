"""Exact periodic sign sums and direct checks of the two-line kernels."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import pi, cos, sin, tanh, acosh, cosh, fsum
from pathlib import Path
from random import Random
import runpy
import json
import numpy as np

sample=runpy.run_path(str(Path(__file__).resolve().parents[1]/"numerics/random_gap.py"))


def check(b):
    if not b:
        raise ArithmeticError("periodic sign or reflection check")


def law(n,w):
    by = Counter()
    for a in product([-1,1],repeat=n):
        flips = sum(s!=t for s,t in zip(a,a[1:]+a[:1]))
        check(flips%2==0)
        by[abs(sum(a))] += w**flips
    z = sum(by.values())
    check(z==(1+w)**n+(1-w)**n)
    return {k:v/z for k,v in by.items()}


def laurent(n,w):
    # Trace for determinant 1-w^2 and trace x+1/x.
    a,b = {0:F(2)},{1:F(1),-1:F(1)}
    for _ in range(n-1):
        c = {}
        for k in range(-n,n+1):
            z = b.get(k-1,0)+b.get(k+1,0)-(1-w*w)*a.get(k,0)
            if z:
                c[k] = z
        a,b = b,c
    check(all(v>=0 for v in b.values()))
    s = sum(b.values())
    return {k:(2 if k else 1)*v/s for k,v in b.items() if k>=0}


def R(s,t):
    return np.array([[cos(t),s*sin(t)],[s*sin(t),-cos(t)]])


def matrices(t,d):
    z=np.eye(2)
    J=np.zeros((2,2))
    for s in (-1,1):
        A=z.copy()
        for j in range(d):
            A=A @ R((-1)**j*s,t)
        J+=A/2
    return J


def check_matrix(n,w,weights):
    a = np.arcsin(float(w))
    worst = 0.
    peak=0.
    scale = 1/cos(a)
    base = cosh(n*acosh(scale))
    for i in range(n+1):
        v=cos(pi*i/n)
        t=np.arccos(v/scale)
        M=sum(float(val)*matrices(t,d) for d,val in weights.items())
        want=(-1)**i/base
        diag=np.diag([want,(-1)**n*want])
        worst=max(worst,float(abs(M-diag).max()))
        peak=max(peak,float(np.linalg.norm(M,ord=2)))
    second = sum(float(m)*d*d for d,m in weights.items())
    rel = abs(second/(n*tanh(n*acosh(scale))/sin(a))-1)
    check(worst<5e-13 and rel<1e-12)
    return worst,rel,peak


def all_words():
    # H=(I+R)/2 on linear tests. Check all words of length <= 5.
    tests=0
    worst=0.
    for t in (.23,.64,pi/2):
        p,q=(R(i,t) for i in (-1,1))
        I=np.eye(2)
        for n in range(6):
            for word in product(range(4),repeat=n):
                M=I
                by={():1}
                for j in word:
                    U=(p,q)[j%2]
                    M=M @ (U if j<2 else (I+U)/2)
                    updated=Counter()
                    for h,v in by.items():
                        k=j%2
                        b=h[:-1] if h and h[-1]==k else h+(k,)
                        updated[b]+=v if j<2 else v/2
                        if j>=2:
                            updated[h]+=v/2
                    by=updated
                f=fsum(z*cos(len(h)*t) for h,z in by.items())
                g=fsum(z*cos(len(h)*(pi-t)) for h,z in by.items())
                worst=max(worst,abs(float(M[0,0])-f),abs(float(M[1,1])-g))
                tests+=1
    check(worst<5e-14)
    return tests,worst


def main():
    cases=states=0
    worst=second=0.
    for w,n in product([F(1,6),F(2,5),F(3,4)],range(1,13)):
        z=law(n,w)
        check(z==laurent(n,w))
        x,y,_=check_matrix(n,w,z)
        worst=max(worst,x)
        second=max(second,y)
        cases+=1
        states+=2**n
    words,word_error=all_words()
    rng=Random(937810)
    d=[sample["capped"](rng,16,pi/18) for _ in range(50000)]
    observed=fsum(t*t for t in d)/len(d)
    goal=16*tanh(16*acosh(1/cos(pi/18)))/sin(pi/18)
    check(abs(observed/goal-1)<.025)
    print(json.dumps(dict(status="PASS",rational_cases=cases,states=states,
                          matrix_error=worst,relative_moment_error=second,
                          word_checks=words,word_error=word_error,
                          sample_mean_square=observed,prediction=goal),
                     indent=2,allow_nan=False))


if __name__=="__main__":
    main()
