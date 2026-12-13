"""Slab weights and a rectangular flux recursion. Python 3.12, stdlib only."""
from fractions import Fraction as Q
from pathlib import Path
import json
import runpy

HERE=Path(__file__).resolve().parent
M=runpy.run_path(str(HERE/"boundary_check.py"))
check=M["check"]
# In order of increasing distance from the nearer fixed end.
CASES=((0,0),(2,1),(1,0),(2,1),(1,0),(2,0),(2,0))
FORCE=(910,1510,1560,1720,1720,1743,1759)
Z=Q(13,8)
A=(3574769,4527092,5982929,8379743,12432633,19197090,30343298,48747308,78978509)
U=(1413674,1407591,1353946,1158069,1089892,1045917,1023208,1007538,998913)


def allowed(j,x):
    # First coordinate is in the direction of the distinguished link.
    # Spatial links use coordinate 1 as outward time near an end.
    if j==0:
        return -3<=x[0]<=0 and max(map(abs,x[1:]))<=2
    if j in (1,3):
        return (-2<=x[0]<=3 and (-3 if j==1 else -2)<=x[1]<=(j-1)//2
                and max(map(abs,x[2:]))<=2)
    if j in (2,4):
        return (2-j)//2<=x[0]<=3 and max(map(abs,x[1:]))<=2
    d=j-3
    return -d<=x[0]<=d+1 and max(map(abs,x[1:]))<=d


def verify_templates():
    data=json.loads((HERE/"slab_trees.json").read_text("ascii"))
    check(data["scale"]==10**12 and len(data["classes"])==len(CASES),"format")
    out=[]
    for j,(t,k) in enumerate(CASES):
        row=data["classes"][j]
        check(row["kind"]==[t,k],"shape")
        v,rec=M["placement"](t,k,row,lambda t,k,x:allowed(j,x))
        check(v>=Q(FORCE[j],1000),"insufficient force")
        out.append(rec)
    return out


def neighbors(i,s):
    if i%2==0:
        pairs={i:6,i-1:6,i+1:6}
    else:
        pairs={i:12,i-1:2,i+1:2,i-2:1,i+2:1}
    return {j:n for j,n in pairs.items() if 0<=j<=2*s-2}


def data(i,s):
    r=min(i,2*s-2-i)
    a=Q(A[r],10**6) if r<len(A) else Z**(r+1)
    u=Q(U[r],10**6) if r<len(U) else (Q(997,1000) if i%2==0 else Q(1))
    if r!=i:
        a=Z**(2*s)/a
    return a,u,Q(FORCE[min(r,5 if r<=6 else 6)],1000)


def margin(i,s):
    a,u,f=data(i,s)
    k=1+f
    for j,n in neighbors(i,s).items():
        b,v,_=data(j,s)
        k-=n*(Q(1,56)+(a/b+b/a)*v/(16*u))
    return k


def weights():
    c=[]
    for s in (12,13,14,16,20,71):
        k=[margin(i,s) for i in range(2*s-1)]
        check(min(k)>Q(1,20000) and k==k[::-1],"slab margins")
        for i in range(11,2*s-12):
            check(k[i]>Q(1,600),"bulk margin")
        check(k[0]>Q(17,100) and k[1]>Q(7,100),"end margin")
        c.append(k[:11])
    check(all(row==c[0] for row in c),"end independence")
    # Integrated seam energies at most 3 A for time links and A for spatial links.
    cap=4*(3*Q(A[0],10**6)**2/Q(17,100)+Q(A[1],10**6)**2/Q(7,100))
    check(cap<2200,"kernel bound")
    return dict(first_margins=[float(q) for q in c[0]],coefficient=str(cap))


def exp_small(x,n=30):
    check(0<=x<n+2,"exponent")
    t=p=Q(1)
    for j in range(1,n+1):
        t=t*x/j
        p+=t
    return p,p+t*x/(n+1)/(1-Q(x,n+2))


def energies():
    r=Q(27,200)
    check(r*exp_small(Q(9,10))[1]<Q(1,3),"covariance extension")
    b=Q(14,25)
    check(b+Q(9,20)/3==Q(71,100),"mean extension")
    b1=Q(71,100)
    temporal=Q(36,25)*(r*(6+30*(b*b-Q(2,3)*b**3))
                         +Q(1,48)*(6+30*b1*b1))
    space=3*Q(36,25)*(Q(5,8)*r+Q(3,8)/3)
    check(temporal<3 and space<1,"three colors")
    # For the sphere case use only Var <= 1 and |mean| <= 3u/4.
    temporal2=Q(1,4)*(6+30*Q(3,4)**2/3)
    check(temporal2<3 and 3*Q(1,4)<1,"two colors")
    return dict(time=str(temporal),space=str(space),time_two=str(temporal2))


def flux():
    C=2200
    s,t,x,l=400,30,500,475
    lo,hi=exp_small(Q(1))
    check(C*24*x*x*hi**365<Z**(2*s),"long start")
    check(C*s*x*x<17*Z**48,"short start")
    check(Q(t,24)*(365-17)>=434,"first power")
    check(C*s*t*4*x*hi**434<Z**(2*l),"transverse")
    check(16<hi**14 and 16<lo**14,"growth")
    check(3*x<=60*(x-l) and 2*61**2-1<lo**9,"two changes")
    check(C*s*(4*x)**2<Z**(2*t) and 32<Z**(2*t),"short budget")
    check(C*(4*x)**3<Z**(2*s) and 64<Z**(2*s),"long budget")
    check(14+420==434 and 4*(14-9-1)-2>=14,"induction")
    check(Q(420,s*t)==Q(7,200),"area")
    return dict(rate_half=str(Z),kernel_constant=C,base=[s,24,x,x],first_power="5/4",
                next_base=[s,t,x,x],area="7/200")


def main():
    rows=verify_templates()
    print(json.dumps(dict(status="PASS",trees=sum(e["trees"] for e in rows),
        placements=sum(e["placements"] for e in rows),entries=sum(e["cut_entries"] for e in rows),
        weights=weights(),integrals=energies(),flux=flux(),details=rows),indent=2))


if __name__=="__main__":
    main()
