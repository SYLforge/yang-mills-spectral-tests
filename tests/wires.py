"""Exact coefficients and integer contraction tests for fundamental SU(2) wires.

Use --full for the uncompressed check in a separate Rust program. Use
--case 8 or --case 9 to select just one of the two longest examples.
"""
import argparse
from fractions import Fraction as Q
from math import factorial, isqrt, log
from functools import lru_cache
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
SCALE=10**8

# beta ceiling, exponential weight, history, multiplicity level
CASES=(
    ("1/2","89/20",7,1),
    ("64/125","17/4",7,1),
    ("7/10","11/5",9,1),
    ("3/4","15/8",9,1),
    ("4/5","73/50",9,3),
    ("41/50","13/10",9,3),
    ("5/6","23/20",9,3),
    ("167/200","9/8",9,3),
    ("21/25","16/15",11,3),
    ("841/1000","103/100",11,3),
)


def need(cond,why):
    if not cond:
        raise ArithmeticError(why)


def mul(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for a,u in enumerate(p):
        for b,v in enumerate(q):
            r[a+b]+=u*v
    return r


@lru_cache(None)
def moments(b):
    t=b*b/4
    p=[t**j/(factorial(j)*factorial(j+1)) for j in range(13)]
    y=[Q(1)]
    for _ in range(6):
        y=mul(y,p)
    # Successive terms after degree 12 have ratios at most t/(13*14).
    tail=p[-1]*t/(13*14-t)
    err=(sum(p)+tail)**6-sum(y)
    need(0<err<Q(1,10**25),"Taylor tail")
    @lru_cache(None)
    def V(m,n):
        x=w=Q(1)
        for i,v in enumerate(y[1:],1):
            w*=Q((i+1)**2,(i+m+1)*(i+n+1))
            x+=v*w
        return x,x+err
    return V


def ceiling(q):
    s=isqrt((q.numerator*SCALE**2)//q.denominator)
    n=s if s*s*q.denominator==q.numerator*SCALE**2 else s+1
    need(Q(n,SCALE)**2>=q,"square root upper")
    return n


def upper_root(q,d):
    l,r=0,d
    need(0<q<=1,"Gram range")
    while r>l+1:
        j=(l+r)//2
        if Q(j,d)**12>=q:
            r=j
        else:
            l=j
    need(Q(r,d)**12>=q,"twelfth root upper")
    return Q(r,d)


def setup(b,l):
    V=moments(b)
    g=[[Q(1) if i==j else upper_root(V(i,j)[1]**2/(V(i,i)[0]*V(j,j)[0]),10**9)
        for j in range(l+1)] for i in range(l+1)]
    B=[g[min(i+1,l)][0]/g[i][0] for i in range(l+1)]
    r=[[g[min(i+1,l)][j]/(g[i][j]*B[i]) for j in range(l+1)] for i in range(l+1)]
    R=[[max(r[a][v] for a in range(i,l+1) for v in range(j+1)) for j in range(l+1)]
       for i in range(l+1)]
    return g,B,R


def roundup(q):
    return -(-q.numerator*SCALE//q.denominator)


def inp(b,z,k,L):
    need(0<b<1 and 5*b*b<4 and z>1,"coupling range")
    n=(k+1)//2
    V=moments(b)
    g,B,R=setup(b,L)
    out=[k,L]
    for j in range(L+1):
        d=max(1-R[j][i]/R[j][i+1] for i in range(L))
        need(0<=d<1,"fractional loss")
        out+=[roundup(d)]+[roundup(q) for q in R[j]]
    for i in range(n+1):
        q=(b/(2*(i+2)))**2
        if i<n:
            q*=V(i+1,i+1)[1]/V(i,i)[0]
        # At i=n the ratio of diagonal norms is bounded by one at
        # this and every higher multiplicity, and i>=L.
        a=B[min(i,L)]**6
        out+=[ceiling(q*(u*a)**2) for u in (z,1/z,Q(1))]
    return " ".join(map(str,out))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--full",action="store_true",help="uncompressed, about 4.2 GiB at history 11")
    ap.add_argument("--case",type=int,choices=range(len(CASES)))
    ap.add_argument("--threads",type=int,default=3,help="threads used by --full")
    args=ap.parse_args()
    need(1<=args.threads<=16,"thread count")
    records=[]
    with TemporaryDirectory(prefix="wire-check-") as folder:
        exe=Path(folder)/("judge.exe" if os.name=="nt" else "judge")
        name="wire_full.rs" if args.full else "wire_steps.rs"
        subprocess.run(["rustc","--edition=2021","-O","-C","overflow-checks=yes",
                        HERE/name,"-o",exe],check=True)
        for i,(beta,exp_m,k,L) in enumerate(CASES):
            if args.case is not None and args.case!=i:
                continue
            print("wire case",i,beta,exp_m,k,file=sys.stderr,flush=True)
            line=inp(Q(beta),Q(exp_m),k,L)
            t=subprocess.run([exe,str(args.threads)],input=line,text=True,check=True,
                             stdout=subprocess.PIPE)
            result=t.stdout.split()
            need(len(result)==5 and result[0]=="PASS","walk comparison")
            states,steps,reserve,maximum=map(int,result[1:])
            wanted=6**k if args.full else {7:11463,9:274983,11:7302932}[k]
            need(states==wanted and min(steps,reserve,maximum)>0,"count or residual")
            records.append(dict(beta=beta,exp_m=exp_m,rate_display=log(float(Q(exp_m))),
                                history=k,cap=L,states=states,rounds=steps,
                                minimum_integer_reserve=reserve,maximum_entry=maximum))
    print(json.dumps(dict(status="PASS",full=args.full,cases=records),indent=2))


if __name__=="__main__":
    main()
