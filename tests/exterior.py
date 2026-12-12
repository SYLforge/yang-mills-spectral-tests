"""Finite checks for the exterior-power criterion. Standard library only."""
from fractions import Fraction as Q
from math import comb,factorial,ceil
import json


def need(condition,message):
    if not condition:
        raise ArithmeticError(message)


def colors(k):
    p=k+1
    a=[1]+[0]*p
    for _ in range(k):
        for degree in range(1,p+1):
            for j in range(degree,p+1):
                a[j]+=a[j-degree]
    return a[p]


def constants(k,d,b=None,step=Q(1)):
    p=k+1
    R=colors(k)
    if b is None:
        b=k+R-1
    need(step>0 and b>=p and (R-1)*step<=b-k, "bad sample grid")
    W=max(ceil((4*k*b-k)/step),6*(R-1))
    C=sum(2**j*comb(W,j) for j in range(R))
    H=p**p
    M=H**2*((1+factorial(k))*C+factorial(k))
    D=M**(d-1)
    return dict(dimension=d,k=k,R=R,b=b,W=W,C=C,H=H,M=M,D=D,den=4*H*D**2)

def elementary(values,p):
    a=[1]+[0]*p
    for x in values:
        for j in range(p,0,-1):
            a[j]+=x*a[j-1]
    return a[p]


def newton(values,p):
    e=[Q(1)]
    z=[sum(x**m for x in values) for m in range(1,p+1)]
    for j in range(1,p+1):
        e.append(sum((-1)**a*z[a]*e[j-1-a] for a in range(j))/j)
    return e[-1]


def scalar_trials():
    from itertools import combinations_with_replacement
    trials=0
    for row in combinations_with_replacement(range(5),6):
        if not row[-1]:
            continue
        u=[Q(x,row[-1]) for x in row[::-1]]
        s=sum(u)
        for k in range(1,5):
            p=k+1
            B=elementary(u,p)
            need(B==newton(u,p),"cycle identity")
            need(sum(u[k:])**k<=factorial(k)*B,"tail inequality")
            F=B/s**p
            if F*p**p<1:
                need(s<p and B<=p**p*F,"maximum weight")
            need(elementary([x*x for x in u],p)<=B*B,"squaring")
            trials+=1
    return trials


def newton_coefficients(nodes,power):
    # Exact coefficients for x^power on a rational grid, including a
    # cluster of almost coincident roots. Divided differences by recursion.
    v=[x**power for x in nodes]
    basis=[Q(1)]
    ans=[Q(0)]*len(nodes)
    for j,z in enumerate(nodes):
        for a,b in enumerate(basis):
            ans[a]+=v[0]*b
        basis=[x-z*y for x,y in zip([0]+basis,basis+[0])]
        v=[(v[i+1]-v[i])/(nodes[i+j+1]-nodes[i]) for i in range(len(v)-1)]
    return ans


def samples():
    # The k=2 signed interpolation size. Integer powers here supplement
    # the analytic estimate, which also covers arbitrary real exponents.
    r=constants(2,4)
    R,W=r["R"],r["W"]
    nodes=[Q(0)]+[1-Q(i,10**8) for i in range(R-1)]
    cases=0
    for p in (R-1,R,27,54,85,W):
        coef=newton_coefficients(nodes,p)
        need(sum(abs(a) for a in coef)<=r["C"],"interpolation cost")
        for x in nodes:
            need(sum(a*x**i for i,a in enumerate(coef))==x**p,"interpolation")
            cases+=1
    return cases


def wilson_double():
    # The thermal inequality of the gauge-cut paper, plus a two-valued
    # constant label. The factor from the label is in [1,2].
    r=constants(2,4)
    L=10_000
    b=Q(64,125)
    e=Q(21,2)*b*b*(r["b"]*L)**3*4000*Q(30,31)**(L-2)
    # exp(e)-1 <= e/(1-e), and the normalized mass outside the two
    # Wilson top copies is at most 1-exp(-e) <= e.
    need(e>0 and e<Q(1,10**120)<Q(1,r["den"]), "four-dimensional example")
    return dict(coupling=str(b),base=L,log_ratio_upper="10^-120",
                threshold_denominator=r["den"],role="uses prior thermal bound")


def entropy(k,d,N):
    """One explicit grid of samples for the effective-count corollary."""
    p=k+1
    need(1<N<p,"entropy input")
    r=constants(k,d,b=2*k,step=Q(k,colors(k)-1))
    # m is chosen divisible by R-1 so the sample nodes are integers
    # in units of the original test length.
    m=r["R"]-1
    while ((N-1)/k)**(m-1)*N**p*4*r["D"]**2>factorial(p):
        m+=r["R"]-1
    return dict(rank=k,d=d,N=str(N),amplification=m,max_ratio=2*k*m)


def main():
    for k,r in [(1,2),(2,10),(3,51),(4,252)]:
        need(colors(k)==r,"colored partitions")
    c=[constants(2,d) for d in (2,4)]
    need(all(s["C"]==249748959008025 and s["M"]==546200973350552133 for s in c),
         "rank-two constants")
    result=dict(status="PASS",constants=c,distribution_tests=scalar_trials(),
                interpolation_values=samples(),thermal_control=wilson_double(),
                effective_counts=[entropy(2,4,N) for N in (Q(2),Q(5,2),Q(29,10))])
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
