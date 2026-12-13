"""Integer geometry and exact contact estimates for the translated trial line.

Closed intervals represent vertices. Each unit step is indexed by its lower
endpoint. The initial walks are enclosed by solid cubes, no sampling law for
the Green current is used here. Include the connector to the first shell
by extending the initial cube only as far as the chosen endpoint.
"""
from collections import namedtuple
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random
import json

Leg = namedtuple("Leg","axis bounds radius kind")
rng = Random(19041979)


def floor2(n):
    return 1 << (n.bit_length()-1)


def require(ok):
    if not ok:
        raise ArithmeticError("tube geometry")


def path(R,h,mode):
    w = floor2(isqrt(h*R))
    r = min(R,floor2(isqrt(w)))
    require(w>=128*R and 8*w<h)
    def draw(j):
        return [j,3*j//2,rng.randint(j,3*j//2)][mode]
    common = [draw(w),draw(w)]
    caps = []
    for source,sgn in [(0,1),(h,-1)]:
        x = [source,0,0]
        cap = []
        j = 8*R
        while j<=w:
            y = [source+sgn*draw(j),*(common if j==w else [draw(j),draw(j)])]
            if j==8*R:
                b = [(min(a-2*R,c),max(a+2*R,c)) for a,c in zip(x,y)]
                cap.append(Leg(-1,b,0,"initial"))
            for axis in range(3):
                z = x.copy()
                z[axis] = y[axis]
                if j>8*R:
                    cap.append(Leg(axis,[tuple(sorted(pair)) for pair in zip(x,z)],r,"cap"))
                x = z
            j *= 2
        caps.append((x,cap))
    (a,first),(b,last) = caps
    require(a[1:]==b[1:] and a[0]<b[0])
    center = Leg(0,list(zip(a,b)),R,"middle")
    return first+[center]+last[::-1]


def interior(leg):
    a = leg.axis
    q = list(leg.bounds)
    l,h = q[a]
    q[a] = (l+8*leg.radius,h-8*leg.radius-1)
    require(a>=0 and q[a][0]<=q[a][1])
    return q


def separation(x,y):
    return max(max(c-b,a-d) for (a,b),(c,d) in zip(x,y))


def validate(legs):
    counts = [0,0]
    for i,leg in enumerate(legs):
        if leg.radius==0:
            continue
        q = interior(leg)
        for j,other in enumerate(legs):
            if i==j:
                continue
            d = separation(q,other.bounds)
            require(d>leg.radius+2)
            if other.kind!="initial":
                require(separation(q,interior(other))>leg.radius+other.radius+2)
            counts[0] += 1
        counts[1] += q[leg.axis][1]-q[leg.axis][0]+1
    return counts


def contact(a,b):
    """Exact union length for a conservative removal rule."""
    removed = 0
    for l in a:
        if l.radius==0:
            continue
        q = interior(l)
        x,y = q[l.axis]
        intervals = []
        for m in b:
            t = 4*max(m.radius,l.radius)+3
            if separation(q,m.bounds)>t:
                continue
            i,j = m.bounds[l.axis]
            intervals.append((max(x,i-t),min(y,j+t)))
        prev = x-1
        for i,j in sorted(intervals):
            require(i<=j)
            removed += max(0,j-max(i-1,prev))
            prev = max(prev,j)
    return removed


def near(n,t):
    """Probability of distance at most t for two iid uniforms of n integers."""
    k = max(0,n-1-t)
    return 1-F(k*(k+1),n*n)


def main():
    for n in range(2,46):
        for t in range(n+2):
            require(near(n,t)==F(sum(abs(x-y)<=t for x,y in
                                     product(range(n),repeat=2)),n*n))
    paths,pairs,checks,steps = 0,0,0,0
    rows = []
    for a in (14,16,20,24,28,32):
        R = 1<<a
        h = R**2
        w = floor2(isqrt(h*R))
        b = [path(R,h,m) for m in ([0,1]+[2]*18)]
        paths += len(b)
        for p in b:
            c,n = validate(p)
            checks += c
            steps += n
            require(contact(p,p)==n)
        for p,q in zip(b,b[1:]):
            require(0<=contact(p,q)<=validate(p)[1])
            pairs += 1
        # The middle has two independent transverse coordinates.
        d = 4*R+3
        close = near(w//2+1,d)
        two = F(h,R)*close**2
        one = F(h,R)*close
        require(two<300 and one>two)
        rows.append([a,w//R,float(two),float(one)])
    return dict(status="PASS",paths=paths,cross_pairs=pairs,
                ordered_separations=checks,integrated_length=str(steps),
                columns=["log2_R","w_over_R","two_axes_bound_over_R",
                         "one_axis_bound_over_R"],rows=rows)


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
