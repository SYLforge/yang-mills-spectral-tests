"""Signed path and cochain identities on the momentum torus.

Use exact rational real blocks for complex numbers. Include zero momentum,
then check the same identity directly on a small periodic array.
"""
from flint import fmpq_mat as Matrix
from random import Random
import json
import numpy as np


I=Matrix([[1,0],[0,1]])
J=Matrix([[0,-1],[1,0]])


def check(b):
    if not b:
        raise ArithmeticError("signed homotopy")


def stage(x,h):
    p=I
    c=0*I
    v=0*I
    for j in range(h):
        c+=p
        if j:
            v-=(h-j)*p
        p=p*x.transpose()
    return c/h,v/h


def exact(xs,m,word):
    p=[(I*(1-t*t)+J*(2*t))/(1+t*t) for t in xs]
    g=[I-q for q in p]
    R=[0*I for q in p]
    H=I
    count=0
    for j in range(m+1):
        for k,z in enumerate(p):
            B,A=stage(z,1<<j)
            R[k]+=H*A
            H=H*B
            check(sum((V*G for V,G in zip(R,g)),0*I)==I-H)
            count+=1
    wrong=0
    for k in range(len(word)):
        d=g[k]*sum((a*b for a,b in zip(R,word)),0*I)
        curl=sum((R[l]*(g[l]*word[k]-g[k]*word[l])
                  for l in range(len(word))),0*I)
        check(H*word[k]+d+curl==word[k])
        wrong+=int(H*word[k]+d-curl!=word[k])
    return count,wrong


def real_space():
    rng=np.random.default_rng(46321)
    L=9
    v=rng.normal(size=(4,L,L,L,L))
    def diff(a,i):
        return a-np.roll(a,-1,axis=i)
    def flow(x):
        current=np.zeros(x.shape[1:])
        h=x.copy()
        for width in [1,2,4]:
            for k in range(4):
                for j in range(1,width):
                    current-=(width-j)*np.roll(h[k],j,axis=k)/width
                h=sum(np.roll(h,j,axis=1+k) for j in range(width))/width
        return current,h
    g,z=flow(v)
    error=0.
    for k in range(4):
        y=np.stack([diff(v[k],j)-diff(v[j],k) for j in range(4)])
        f=flow(y)[0]
        error=max(error,float(abs(v[k]-z[k]-diff(g,k)-f).max()))
    check(error<1e-13)
    return error


def main():
    rng=Random(26179)
    checks=wrong=0
    for j in range(64):
        x=[rng.randrange(-3,4) if j else 0 for _ in range(4)]
        a=[I*rng.randrange(-5,6)+J*rng.randrange(-5,6) for _ in x]
        c,w=exact(x,6,a)
        checks+=c
        wrong+=w
    check(wrong>224)
    print(json.dumps(dict(status="PASS",momentum_points=64,partial_identities=checks,
             curl_identities=256,reverse_sign_rejections=wrong,
             explicit_array_error=real_space()),indent=2))


if __name__=="__main__":
    main()
