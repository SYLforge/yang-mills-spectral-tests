"""Integer reconstruction of a 4D weighted curl by rectangle sums.

Start positions on two axes are averaged over the same t choices.  Group
terms by length, width and temporal base, leaving all three spatial
coordinates free. All tests use zero extension above the support.
"""
from itertools import combinations
import json
import numpy as np


def check(x):
    if not x:
        raise ArithmeticError("rectangle block identity")


def g(u,k):
    return u-np.roll(u,-1,axis=k)


def run(t,seed):
    n=2*t+2
    rng=np.random.default_rng(seed)
    a=rng.integers(-8,9,(4,n,n,n,n),dtype=np.int64)
    p=np.zeros((n,)*4,dtype=np.int64)
    p[(slice(t+1,-1),)*4]=rng.integers(-7,8,(t,)*4,dtype=np.int64)
    total=0
    groups=0
    reversed_sign=0
    no_mixed=0
    def pref(x):
        return np.pad(x,((1,0),(0,0),(0,0),(0,0))).cumsum(axis=0)
    for i,j in combinations(range(4),2):
        # Randomize which of the two axes is propagation.
        if (i+j+t)%2:
            i,j=j,i
        def move(x):
            return np.moveaxis(x,[i,j],[0,1])
        f=move(g(a[i],j)-g(a[j],i))
        w=move(p)
        d=move(g(g(p,i),j))
        v=move(g(p,i))
        xa,xb=pref(move(a[i])),np.pad(move(a[j]),((0,0),(1,0),(0,0),(0,0))).cumsum(axis=1)
        sa=np.pad(f,((1,0),(1,0),(0,0),(0,0))).cumsum(axis=0).cumsum(axis=1)
        target=int((w*f).sum())*t*t
        assembled=0
        wrong=0
        for base in range(t):
            for b in range(t,n-1):
                for width in range(1,n):
                    start=np.arange(t)
                    end=start+width
                    mask=(end>t)&(end<n)
                    if not mask.any():
                        continue
                    x,y=start[mask],end[mask]
                    first=xa[y,base]-xa[x,base]
                    other=xa[y,b+1]-xa[x,b+1]
                    rect=first-other+(xb[y,b+1]-xb[y,base])-(xb[x,b+1]-xb[x,base])
                    values=sa[y,b+1]-sa[x,b+1]-sa[y,base]+sa[x,base]
                    check(np.array_equal(rect,values))
                    weight=d[y-1,b]
                    check(abs(weight).max()<=28)
                    assembled+=int((weight*rect).sum())
                    wrong+=int((v[y-1,b]*rect).sum())
                    total+=int(rect.size)
                    groups+=1
        check(target==assembled)
        reversed_sign+=int(target!=-assembled)
        no_mixed+=int(target!=wrong)
    check(reversed_sign>0 and no_mixed>0)
    return dict(t=t,rectangle_entries=total,groups=groups,
                reversed_sign=reversed_sign,missing_difference=no_mixed)


if __name__=="__main__":
    results=[run(t,7853+151*t) for t in [1,2,3,4,5,6]]
    print(json.dumps(dict(status="PASS",rows=results,
         entries=sum(x["rectangle_entries"] for x in results),
         groups=sum(x["groups"] for x in results)),indent=2))
