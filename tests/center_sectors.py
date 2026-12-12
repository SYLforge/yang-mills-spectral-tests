"""Center twists on one periodic cell. Exact Z2 and Z3 Fourier arithmetic."""
from collections import Counter
from itertools import product, combinations
from fractions import Fraction as Q
import json

EDGES=list(combinations(range(4),2))
MATCH=((0,5),(1,4),(2,3))


def need(q,label):
    if not q:
        raise ArithmeticError(label)


def spectra(q):
    # The commutator of two link lifts is the central generator
    # raised to the alternating form of their two quotient vectors.
    plane=list(product(range(q),repeat=2))
    bucket=Counter()
    for x in product(plane,repeat=4):
        b=tuple((x[i][0]*x[j][1]-x[j][0]*x[i][1])%q for i,j in EDGES)
        bucket[b]+=1
    need(sum(bucket.values())==q**8,"quotient multiplicity")
    samples=list(product(range(q),repeat=6))
    exact={b:sum(n*2**sum((i+j)%q==0 for i,j in zip(a,b))
                 for a,n in bucket.items()) for b in samples}
    # Nonnegative character data saturating the counting inequality.
    bound={b:q*sum(b[i]==b[j]==0 for i,j in MATCH) for b in samples}
    return exact,bound


def real_dft(weights,q,power):
    # 1+w+w^2=0 in the order-three case, w=-1 at order two.
    terms=[0]*q
    for x,w in weights:
        terms[power(x)%q]+=w
    if q==3:
        need(terms[1]==terms[2],"nonreal value")
    return terms[0]-terms[1]


def test(q,z,label):
    den=z[(0,)*6]
    v=list(product(range(q),repeat=3))
    parts=total=0
    highest=Q(0)
    for i in range(4):
        star=[j for j,t in enumerate(EDGES) if i in t]
        other=[j for j in range(6) if j not in star]
        def word(x,u):
            b=[0]*6
            for h,c in zip(other,u):
                b[h]=c
            for h,c in zip(star,x):
                b[h]=c if EDGES[h][0]==i else (-c)%q
            return tuple(b)
        for u in v:
            w=[(x,z[word(x,u)]) for x in v]
            for y in v:
                a=real_dft(w,q,lambda x:sum(l*r for l,r in zip(x,y)))
                need(a>=0,"negative sector")
                total+=1
        w=[(x,z[word(x,(0,0,0))]) for x in v]
        p={y:Q(real_dft(w,q,lambda x:sum(l*r for l,r in zip(x,y))),q**3*den)
           for y in v}
        need(sum(p.values())==1 and all(t>=0 for t in p.values()),"law")
        for j in range(3):
            for x in v:
                if x[j]:
                    continue
                for a in range(q):
                    g=[(b,z[word(tuple(b if h==j else x[h] for h in range(3)),(0,0,0))])
                       for b in range(q)]
                    need(real_dft(g,q,lambda b:b*a)>=0,"partial positivity")
                    parts+=1
            for y in v:
                if y[j]:
                    need(p[y]<=p[tuple(y[h] if h==j else 0 for h in range(3))],
                         "singleton domination")
                    highest=max(highest,p[y])
        need(3*q*highest<=1,"count")
    need((3*q*highest==1)==(label=="matching"),"saturation pattern")
    return dict(q=q,case=label,twists=len(z),ordinary_scaled=den,
                partial=parts,full=total,largest_nonzero_sector=str(highest))


def chain():
    # The cube argument is not a bound without permutation symmetry.
    # With a single active component the nontrivial weight can be 1/2.
    p=[Q(1,2),Q(1,2)]
    need(p[0]-p[1]==0 and p[1]>Q(1,6),"anisotropic check")


def main():
    chain()
    rows=[]
    for q in (2,3):
        z,m=spectra(q)
        rows.extend([test(q,z,"one-cell"),test(q,m,"matching")])
    print(json.dumps(dict(status="PASS",rows=rows),indent=2))


if __name__=="__main__":
    main()
