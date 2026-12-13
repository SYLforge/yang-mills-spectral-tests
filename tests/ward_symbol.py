"""Exact symbol calculation at rational points of unit circles.

Use two by two real blocks over the rationals for each complex scalar.
The oriented-face route does not differentiate the background symbol.
"""
from random import Random
from flint import fmpq as Q, fmpq_mat as Matrix
import json


def eye(n):
    return Matrix([[int(i==j) for j in range(n)] for i in range(n)])


def zero(A):
    return A==Matrix(A.nrows(),A.ncols())


def check(rule):
    if not rule:
        raise ArithmeticError("rational momentum identity")


def tr(A):
    return sum(A[i,i] for i in range(A.nrows()))/2


def herm(A):
    return (A+A.transpose())/2


def sq(A):
    return tr(A.transpose()*A)


def row(k,n):
    return Matrix([[int(j==2*k+i) for j in range(2*n)] for i in range(2)])


def compute(n,rng,choice):
    I=eye(2*n)
    j=Matrix([[0,-1],[1,0]])
    u=[row(i,n) for i in range(n)]
    K=j*rng.choice([1,-1,2,-3])
    B=u[0].transpose()*K*u[0]
    X=[rng.choice([-2,-1,Q(1,2),Q(-1,3),1,0]) for _ in range(n)]
    if not any(X):
        X[-1]=1
    t=[(eye(2)*(1-x*x)+j*(2*x))/(1+x*x) for x in X]
    r=[eye(2)-z for z in t]
    g=sum((v.transpose()*z for v,z in zip(u,r)),Matrix(2*n,2))
    gp=-u[0].transpose()*K
    gpp=-B*gp
    q=sq(g)
    qp=2*tr(gp.transpose()*g)
    qpp=2*(sq(gp)+tr(gpp.transpose()*g))
    check(q>0 and qp==tr(K*(t[0].transpose()-t[0])) and
          qpp==-tr(K*K*(t[0]+t[0].transpose())))
    P=I-g*g.transpose()/q
    H=P*q
    Hp=I*qp-gp*g.transpose()-g*gp.transpose()
    Hpp=I*qpp-gpp*g.transpose()-g*gpp.transpose()-2*gp*gp.transpose()
    check(zero(P*P-P) and zero(Hp*g+H*gp))
    check(zero(Hpp*g+2*Hp*gp+H*gpp))
    opt=gp*g.transpose()/q-P*qp/(2*q)
    D=opt
    if choice=="free":
        def z():
            return eye(2)*rng.randrange(-2,3)+j*rng.randrange(-2,3)
        D+=sum((a.transpose()*z()*b for a in u for b in u),Matrix(2*n,2*n))*P
    if choice=="truncated":
        f=(1-q/(4*n))**7
        D=gp*g.transpose()*(1-f)/q-P*(qp*(1-f)**2/(2*q))
    J=Hpp/2+2*herm(Hp*D)+D.transpose()*H*D-herm(H*B*D)
    E=Matrix(2*n,2*n)
    for a in range(n):
        for b in range(a+1,n):
            curl=r[b]*u[a]-r[a]*u[b]
            if a==0:
                v=r[b]*u[0]*D+K*(curl+u[b])
                w=t[0]*u[b]*D
                p=v+w-u[b]*D
                E+=p.transpose()*p+herm(curl.transpose()*K*(v+2*w))
            else:
                p=curl*D
                E+=p.transpose()*p
    check(zero(E-J))
    if choice=="truncated":
        check(zero(D*g-gp*(1-f)))
        check(zero(J*g+(Hp+D.transpose()*H-H*B/2)*gp*f))
        u=1-f
        v=tr(J)/q+tr(D*D)+tr(D*B)
        rule=((n-1-u)*qpp/(2*q) +
              (-(n-1)*u*u+Q(n-1,2)*u**4+u*u/2)*(qp/q)**2 +
              u*f*sq(K)*(2*sq(r[0])/(q*q)-1/q))
        check(rule==v)
        return [0,0,0,0]
    check(zero(D*g-gp) and zero(J*g))
    actual=tr(J)/q+tr(D*D)+tr(D*B)
    defect=2*sq(herm(P*D*P)+P*qp/(2*q))
    target=Q(n-2,2)*(qpp/q-qp*qp/(q*q))+defect
    check(actual==target)
    if choice=="minimum":
        check(defect==0)
    return [int(tr(D*B)!=0),int(tr(D*D)!=sq(D)),int(defect!=0),int(actual<0)]


if __name__=="__main__":
    r=Random(710951)
    out=[]
    for n in (2,3,4,5,6):
        for label in ("minimum","free","truncated"):
            scores=[compute(n,r,label) for _ in range(40)]
            out.append(dict(n=n,kind=label,cases=len(scores),
                            counts=list(map(sum,zip(*scores)))))
    need4=[o for o in out if o["n"]==4 and o["kind"]=="minimum"][0]
    check(need4["counts"][0]>0 and need4["counts"][1]>0 and need4["counts"][3]>0)
    print(json.dumps(dict(status="PASS",rows=out,
            tests=["commutator_sign_matters","trace_square_not_frobenius",
                   "nonzero_defect","negative_integrand"]),indent=2))
