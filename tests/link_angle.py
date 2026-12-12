"""Uniform two-link maximal-correlation certificate on S^3.

The proof of the one-dimensional interval reductions is in the gauge-cuts note.
All statements below use ball arithmetic from python-flint. No eigensolver,
floating-point quadrature tolerance, or Monte Carlo input is used.
"""
import json
from flint import arb, ctx, fmpq


def need(cond,why):
    if not cond:
        raise ArithmeticError(why)


def moments(arg):
    """Z(sqrt(arg)) and its radial derivative divided by sqrt(arg)."""
    return (arg/4).hypgeom_0f1(2), (arg/4).hypgeom_0f1(3)/4


def nodes(n):
    for i in range(1,n+1):
        angle = arb(fmpq(i,n+1))
        x, s = angle.cos_pi(), angle.sin_pi()**2
        yield x, s, 2*s/(n+1)


def enclose(k, quadrature, p, c, err):
    """One interval in the magnitude k of a self-consistent external field."""
    Z,Zp = moments(k*k)
    if not (Z>0):
        return None
    m = k*Zp/Z
    if not (m<arb(3)/5):
        return None
    d = p*p/2*(arb(1)/4-p*p*(1+m)**2/192)
    a = c/(1+arb("0.003")*k+arb("0.005")*k*k)
    if not (d>0):
        return None
    rows=[]
    for x,s,weight in quadrature:
        z=x-m
        w=1+m*m-2*m*x
        t=k+p*z
        arg=t*t+p*p*s
        zz,zp=moments(arg)
        mult=(-p*m*z).exp()/Z
        aa=mult*(t*zp-m*zz)
        bb=mult*p*zp
        rows.append((weight*(k*x).exp()/Z,z,s,w,aa,bb))

    def ev(function):
        return sum(t*function(*row) for t,*row in rows) + err

    h4=ev(lambda z,s,w,f,g:z**4)**2 + 2*ev(lambda z,s,w,f,g:z*z*s)**2
    h4+=ev(lambda z,s,w,f,g:s*s)**2/5
    if not (h4>0):
        return None
    H=arb("0.85")*p*p*h4.sqrt()
    if not (H<a):
        return None

    def stats(transverse):
        if transverse:
            den=ev(lambda z,s,w,f,g:s)
            num=ev(lambda z,s,w,f,g:s*g)
            raw=ev(lambda z,s,w,f,g:s*w)
        else:
            den=ev(lambda z,s,w,f,g:z*z)
            num=ev(lambda z,s,w,f,g:z*f)
            raw=ev(lambda z,s,w,f,g:z*z*w)
        if not (den>0):
            return None
        U=raw/den
        G=num/den
        if not (0<U<arb(6)/5 and 0<G<1):
            return None
        # A scalar center different from the optimal projection gives an
        # upper bound for the norm of the residual.
        b,r=G.mid(),U.mid()
        if transverse:
            error=ev(lambda z,s,w,f,g:s*(g-b)**2)
            width=ev(lambda z,s,w,f,g:s*(w-r)**2)
        else:
            error=ev(lambda z,s,w,f,g:(f-b*z)**2)
            width=ev(lambda z,s,w,f,g:z*z*(w-r)**2)
        delta=(error/den).abs_upper().sqrt()
        sigma=(width/den).abs_upper().sqrt()
        margin=a*(1+d*U)-G-(delta+arb("0.0045")*sigma)**2/(a-H)
        if not (margin>arb("0.000001")):
            return None
        return margin.lower()
    v=stats(True)
    if v is None:
        return None
    u=stats(False)
    if u is None:
        return None
    return min(u,v)


def certify(beta,coefficient):
    ctx.prec=130
    p=arb(fmpq(*beta))
    c=arb(fmpq(*coefficient))
    limit=arb(31)/10
    q=arb(8)/5
    b=p*q*q
    need((b.exp()-1-b)<arb("0.85")*b*b,"exponential tail")
    need(6*p<limit,"self-consistent fields")
    need(arb(6)/5*p**3*q/96 < arb("0.003"),"linear compensation")
    need(arb(6)/5*p**2/64 < arb("0.005"),"quadratic compensation")
    need(c*(1+arb(".003")*limit+arb(".005")*limit**2)*p*p/8<arb(".0045"),
         "cross-term weight")
    order=28
    err=arb(0,"1e-14")
    need(2*arb(10)**18/(arb(4)**(2*order))/(1-arb(1)/4)<arb("1e-14"),
         "analytic quadrature error")
    quadrature=list(nodes(order))
    # Exact dyadic partitions. The final interval may extend a little beyond
    # 6p, but all centers plus radii used for acceptance fit the 3.1 bound.
    todo=[(j,8) for j in range(792)]  # upper end 3.09375
    need(arb(792)/256>6*p and arb(792)/256<limit,"cover")
    covered=fmpq(0)
    count=0
    min_margin=arb(1)
    depth=0
    while todo:
        j,l=todo.pop()
        width=arb(1)/(2**l)
        k=arb((2*j+1)*width/2,width/2)
        val=enclose(k,quadrature,p,c,err)
        if val is not None:
            covered+=fmpq(1,2**l)
            count+=1
            depth=max(l,depth)
            min_margin=min(min_margin,val)
        else:
            need(l<24,"subdivision failed at "+k.str(16))
            todo.extend(((2*j,l+1),(2*j+1,l+1)))
    need(covered==fmpq(792,256),"dyadic total")
    return dict(status="PASS",coefficient=str(fmpq(*coefficient)),beta_ceiling=str(fmpq(*beta)),
                intervals=count,max_depth=depth,field_span=str(covered),
                lower_margin=min_margin.str(8),precision=ctx.prec,quadrature_order=order)


def main():
    return dict(status="PASS",cases=[certify((64,125),(507,4000)),
                                     certify((1,2),(31,250))])


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
