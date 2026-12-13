"""Single-layer tests on Q8, including an explicit closed matrix product.

No numerical integration. Wilson beta = log(4/3), weights scaled by 12.
The ring is a two-dimensional example. Four-dimensional constants are
checked separately and require the two-link proofs in the text.
"""
from fractions import Fraction as Q
from itertools import product
from math import acosh
import json


def test(b,s):
    if not b:
        raise ArithmeticError(s)


# Signed basis vectors 1,i,j,k have labels 0,1,2,3 and negatives add 4.
G=range(8)


def mult(x,y):
    a,b=x%4,y%4
    sign=(x//4)^(y//4)
    if a and b and (a==b or b!=a%3+1):
        sign^=1
    return (a^b)+4*sign


def inv(x):
    return (x^4) if x%4 else x


def word(*w):
    a=0
    for q in w:
        a=mult(a,q)
    return a


def weight(x):
    return (16 if x==0 else 9 if x==4 else 12)


def bond(a,b):
    return [[weight(word(x,b,inv(y),inv(a))) for y in G] for x in G]


def mat(a,b):
    return [[sum(i*j for i,j in zip(r,c)) for c in zip(*b)] for r in a]


def trace(a):
    return sum(r[i] for i,r in enumerate(a))


def power(a,k):
    b=[[int(i==j) for i in range(len(a))] for j in range(len(a))]
    for _ in range(k):
        b=mat(b,a)
    return b


def reduce_pair(a,b,n,l):
    left=power(bond(0,0),l)
    right=mat(power(bond(0,0),n-l-1),bond(a,b))
    return [[left[x][y]*right[y][x] for y in G] for x in G]


def action(joint):
    # Real matrix of q -> E[X q conjugate(Y)] before dividing by Z.
    a=[[0]*4 for _ in range(4)]
    for i,x,y in product(range(4),G,G):
        v=word(x,i,inv(y))
        a[v%4][i]+=joint[x][y]*(1 if v<4 else -1)
    return a


def compare_rings():
    rho=Q(7,25)
    k=1-rho*(3+Q(1,3))
    test(k==Q(1,15) and Q(16-9,16+9)==rho,"angular budget")
    records=[]
    pairs=0
    for n in (6,10,14):
        m=[[0]*8 for _ in G]
        largest=Q(0)
        for a,b in product(G,G):
            for l in range(1,n//2+1):
                joint=reduce_pair(a,b,n,l)
                z=sum(map(sum,joint))
                if l==1:
                    m[a][b]=z
                test(m[a][b]==z,"pair normalization")
                test(all(joint[x][y]==joint[x^4][y^4] for x,y in product(G,G)),
                     "center symmetry")
                v=Q(sum(s*s for row in action(joint) for s in row),z*z)
                test(v<=(2/k/3**l)**2,"two-point estimate")
                pairs+=1
        delta=2*Q(1,9)/k/3**(n-2)
        test(delta<1,"domain")
        cap=delta/(1-delta)
        c=[[m[x][y]-m[x][y^4] for y in G] for x in G]
        for x,y in product(G,G):
            r=Q(abs(c[x][y]),2*m[x][y])
            largest=max(largest,r)
            test(r<=cap,"kernel estimate")
        for j in (1,2,5,11):
            p=Q(trace(power(c,j)),2**j*trace(power(m,j)))
            s=n*j
            test(p==Q(7**s,97**s+3+7**s) and p<=cap**j,"charged power sum")
        records.append(dict(length=n,largest_kernel_ratio=str(largest),bound=str(cap)))
    return pairs,records


def orientation():
    # All three horizontal slices differ. Use the first two bonds of the
    # loop as the arc between its endpoints. No holonomy reduction.
    views=((1,2,3),(0,5,2),(3,2,5))
    steps=[]
    for a,b in zip(views,views[1:]):
        joint=[[0]*8 for _ in G]
        entries=[]
        for X in product(G,repeat=3):
            w=1
            for i in range(3):
                w*=weight(word(X[i],b[i],inv(X[(i+1)%3]),inv(a[i])))
            joint[X[0]][X[2]]+=w
            entries.append((X[0],X[2],w))
        steps.append((action(joint),entries))
    first=word(*views[0][:2])
    last=word(*views[2][:2])
    def evaluate(q,r):
        return (1 if (q^r)==0 else -1 if (q^r)==4 else 0)
    exact=0
    for (x,y,u),(a,b,v) in product(steps[0][1],steps[1][1]):
        exact+=u*v*evaluate(word(x,a,last,inv(b),inv(y)),first)
    s=1 if first//4==last//4 else -1
    forward=s*mat(steps[0][0],steps[1][0])[first%4][last%4]
    reverse=s*mat(steps[1][0],steps[0][0])[first%4][last%4]
    test(exact==forward and forward!=reverse and forward!=0,"ordered matrix product")
    return dict(configurations=8**6,direct=exact,ordered=forward,reversed=reverse)


def rates():
    out=[]
    for group,ceiling,rho in (("SU(2)","1/2",Q(31,250)),("SU(2)","64/125",Q(507,4000)),
                              ("SU(3)","6/5",Q(1,8))):
        x=1/(2*rho)-2
        test(x>1 and 1-rho*(4+2*x)==0,"critical rate")
        test(1-rho*(4+3+Q(1,3))>0,"example strict rate")
        out.append(dict(group=group,ceiling=ceiling,cosh=str(x),area_display=acosh(float(x))))
    return out


if __name__=="__main__":
    test(all(word(x,inv(x))==0 for x in G),"inverse")
    test(all(word(mult(a,b),c)==word(a,mult(b,c)) for a,b,c in product(G,repeat=3)),"associativity")
    pairs,rows=compare_rings()
    print(json.dumps(dict(status="PASS",rings=rows,static_cases=pairs,order=orientation(),
                          four_dimensional=rates()),indent=2))
