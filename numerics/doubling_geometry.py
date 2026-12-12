"""Two simultaneous cuts interpolate between one 2L and two L circles."""
from pathlib import Path
import runpy
import json
import numpy as np

HERE=Path(__file__).resolve().parent
cpu=runpy.run_path(str(HERE/"lattice.py"))
check=cpu["check"]


def cut_path(beta,parts,route):
    z=np.linspace(0.,1.,parts+1)
    if route=="parallel":
        return np.array([(beta,t,t) for t in z])
    if route=="serial":
        return np.array([(beta,t,0) for t in z]+[(beta,1.,t) for t in z[1:]])
    if route=="thermal":
        return np.array([(beta*(1-t),0.,0.) for t in z]+[(beta*t,1.,1.) for t in z[1:]])
    if route=="null":
        return np.array([(beta,t,1-t) for t in z])
    raise ValueError(route)


def active(lat,left,right):
    # Independent enumeration of the active loops using the successor
    # permutation of time layers. No reuse of the stored coefficients.
    nt=lat.dims[3]
    L=nt//2
    ts=[(i+1)%nt for i in range(nt)]
    if left:
        ts[0]=(L+1)%nt
    if right:
        ts[L]=1
    if left==right:
        visited=set()
        lengths=[]
        for i in range(nt):
            if i in visited:
                continue
            t=i
            size=0
            while t not in visited:
                visited.add(t)
                t=ts[t]
                size+=1
            check(t==i,"time cycle")
            lengths.append(size)
        check(lengths==([L,L] if left else [nt]),"wrong components")
    expected=set()
    for x in lat.sites:
        t=x[3]
        for a in range(3):
            if lat.mode=="stack" and a!=1:
                continue
            for b in range(3 if lat.mode=="stack" else a+1,4):
                i=3 if ts[t]==(t+1)%nt else 4
                v=i if b==3 else b
                z=x[:3]+(ts[t],) if b==3 else lat.step(x,b)
                expected.add((lat.ids[x,a],lat.ids[lat.step(x,a),v],
                              -lat.ids[z,a],-lat.ids[x,v]))
    weights=lat.coef @ np.array([1,left,right])
    check(set(weights)=={0,1},"corner weights")
    check(set(map(tuple,lat.faces[weights==1]))==expected and
          len(expected)==lat.nbase,"wrong active plaquettes")


def verify():
    rng=np.random.default_rng(467010)
    worst=0.
    results=[]
    for dims in [(3,2,2,4),(4,4,4,4),(6,6,6,6)]:
        for mode in ("stack","wilson"):
            lat=cpu["Lattice"](dims,mode,divide=True)
            for a in (0,1):
                for b in (0,1):
                    active(lat,a,b)
            q=cpu["unit"](rng.normal(size=(lat.size,4)))
            v=lat.scores(q)
            shift=np.empty_like(q)
            for i,(x,k) in enumerate(lat.links):
                shift[lat.ids[lat.step(x,3,dims[3]//2),k]-1]=q[i]
            for actual,expect in [(lat.scores(q,True),v),(lat.scores(lat.gauge(q,rng)),v),
                                  (lat.scores(shift),v[[0,2,1]])]:
                worst=max(worst,float(np.max(abs(actual-expect))))
            for i in rng.choice(lat.size,40,replace=False):
                s,t=rng.uniform(size=2)
                x=q.copy()
                x[i]=cpu["unit"](rng.normal(size=4))
                diff=(lat.scores(x)-v) @ np.array([1,s,t])
                estimate=lat.field(q,i,s,t) @ (x[i]-q[i])
                worst=max(worst,abs(float(diff-estimate)))
            results.append(dict(model=mode,dims=dims,active=lat.nbase))
    check(worst<1.e-9,"numerical disagreement")
    return dict(status="PASS",geometries=results,max_error=worst)


if __name__=="__main__":
    print(json.dumps(verify(),indent=2))
