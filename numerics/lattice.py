"""Four-dimensional Wilson links with two interpolating, oppositely shifted seams.

Site axes x,y,z,t, with x the shifted direction. The action exponent is
beta * (base + s * left + t * right). Scores are stored before multiplying
by beta. Constant terms are omitted. Signed links are one-based.
"""
from itertools import product
from math import prod
import json
import numpy as np


def check(ok,msg):
    if not ok:
        raise ValueError(msg)


def mul(a,b):
    w,x,y,z = np.moveaxis(a,-1,0)
    v,i,j,k = np.moveaxis(b,-1,0)
    return np.stack((w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,
                     w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v),axis=-1)


def unit(x):
    return x/np.linalg.norm(x,axis=-1,keepdims=True)


def adj(x):
    return x*np.array([1.,-1.,-1.,-1.])


def read(q,indices):
    a=q[np.abs(indices)-1]
    return np.where((indices<0)[...,None],adj(a),a)


def matrix(q):
    a,b,c,d=np.moveaxis(q,-1,0)
    return np.stack((a+1j*b,c+1j*d,-c+1j*d,a-1j*b),axis=-1).reshape(q.shape[:-1]+(2,2))


class Lattice:
    def __init__(self,dims,mode="wilson",*,divide=False):
        self.dims = tuple(int(l) for l in dims)
        check(len(dims)==4 and min(dims)>=2 and dims[3]%2==0 and dims[3]>=4,"lattice sizes")
        check(mode in ("wilson","stack"),"unknown lattice")
        self.mode=mode
        self.volume=prod(self.dims)
        self.sites=list(product(*(range(l) for l in self.dims)))
        half=self.dims[3]//2
        self.divide=divide
        self.seams={0:half,half:half} if divide else {0:1,half:-1}
        jump_axis=3 if divide else 0

        # The extra link in direction 4 goes to a shifted upper site.
        # With divide=True both horizontal cuts are reconnected in time,
        # replacing a time circle of length 2L by two of length L.
        self.links=[]
        self.ids={}
        self.ends=[]
        for x in self.sites:
            for mu in range(5 if x[3] in self.seams else 4):
                y=self.step(x,min(3,mu))
                if mu==4:
                    y=self.step(y,jump_axis,self.seams[x[3]])
                self.ids[x,mu]=len(self.links)+1
                self.links.append((x,mu))
                self.ends.append((x,y))
        self.size=len(self.links)
        faces=[]
        coeff=[]
        labels=[]
        for x in self.sites:
            for mu in range(3):
                if mode=="stack" and mu!=1:
                    continue
                for nu in range(3 if mode=="stack" else mu+1, 5 if x[3] in self.seams else 4):
                    top=self.step(x,min(nu,3))
                    if nu==4:
                        top=self.step(top,jump_axis,self.seams[x[3]])
                    loop=(self.ids[x,mu],self.ids[self.step(x,mu),nu],
                          -self.ids[top,mu],-self.ids[x,nu])
                    check(len(set(map(abs,loop)))==4,"repeated link in a face")
                    oriented=[self.ends[abs(j)-1][::1 if j>0 else -1] for j in loop]
                    check(all(oriented[j][1]==oriented[(j+1)%4][0] for j in range(4)),
                          "nonclosed Wilson loop")
                    co=[1,0,0]
                    if nu>=3 and x[3] in self.seams:
                        co[0]=int(nu==3)
                        co[1+(x[3]==half)]=1 if nu==4 else -1
                    faces.append(loop)
                    coeff.append(co)
                    labels.append((x,mu,nu))
        self.faces=np.asarray(faces,dtype=np.int32)
        self.coef=np.asarray(coeff,dtype=np.int32)
        self.labels=labels
        self.nbase=int(self.coef[:,0].sum())
        check(self.nbase==self.volume*(6 if mode=="wilson" else 1),"face count")
        check(np.all(self.coef[:,1:].sum(axis=0)==0),"score constants")
        self._colored_staples()

    def step(self,x,mu,inc=1):
        return x[:mu]+((x[mu]+inc)%self.dims[mu],)+x[mu+1:]

    def _colored_staples(self):
        incident=[[] for _ in self.links]
        neighbors=[set() for _ in self.links]
        for p,row in enumerate(self.faces.tolist()):
            for j,link in enumerate(row):
                rest=row[j+1:]+row[:j]
                i=abs(link)-1
                incident[i].append(rest+[(p+1) if link>0 else -(p+1)])
                neighbors[i].update(abs(z)-1 for z in rest)
        # Greedy coloring in fixed direction/site order. Every nonconstant
        # conditional is updated once per sweep, with no intra-color conflicts.
        color=[-1]*self.size
        for i in sorted(range(self.size), key=lambda i:(self.links[i][1],i)):
            if incident[i]:
                used={color[j] for j in neighbors[i]}
                color[i]=next(v for v in range(len(used)+1) if v not in used)
        self.colors=[np.flatnonzero(np.array(color)==v).astype(np.int32)
                     for v in range(max(color)+1)]
        for row in self.faces:
            tags=[color[abs(int(link))-1] for link in row]
            check(min(tags)>=0 and len(set(tags))==4,"conflict")
        self.maxdeg=max(map(len,incident))
        self.staples=np.zeros((self.size,self.maxdeg,4),np.int32)
        for i,st in enumerate(incident):
            if st:
                self.staples[i,:len(st)]=st

    def scores(self,q,matrices=False):
        u=read(q,self.faces)
        if matrices:
            v=matrix(u)
            a=np.trace(v[:,0]@v[:,1]@v[:,2]@v[:,3],axis1=-2,axis2=-1).real*.5
        else:
            a=mul(mul(u[:,0],u[:,1]),mul(u[:,2],u[:,3]))[:,0]
        return a @ self.coef

    def field(self,q,i,s,t):
        co=self.coef @ np.array([1.,s,t])
        result=np.zeros(4)
        for a,b,c,p in self.staples[i]:
            if p==0:
                break
            v=read(q,np.array([a,b,c]))
            prod=mul(mul(v[0],v[1]),v[2])
            result+=co[abs(p)-1]*(adj(prod) if p>0 else prod)
        return result

    def gauge(self,q,rng):
        gx=unit(rng.normal(size=(*self.dims,4)))
        return np.stack([mul(mul(gx[x],u),adj(gx[y])) for u,(x,y) in zip(q,self.ends)])

    def permute(self,q,exchange):
        """Exact permutations for (s,t) -> (1-s,1-t) and (s,t) -> (t,s)."""
        check(not self.divide,"permutation for the spatial shift geometry only")
        half=self.dims[3]//2
        def site(x):
            a,b,c,d=x
            if exchange:
                return ((-a+int(1<=d<=half))%self.dims[0],b,c,d)
            return (a,b,c,(half+1-d)%self.dims[3])
        out=np.empty_like(q)
        seen=set()
        for i,((x,mu),(x0,x1)) in enumerate(zip(self.links,self.ends)):
            inv=(mu==0) if exchange else (mu>=3)
            nu=(7-mu) if exchange and x[3] in self.seams and mu>=3 else mu
            a,b=(site(x1),site(x0)) if inv else (site(x0),site(x1))
            j=self.ids[a,nu]-1
            check(self.ends[j]==(a,b) and j not in seen,"link automorphism")
            seen.add(j)
            out[j]=adj(q[i]) if inv else q[i]
        return out


def verify():
    rng=np.random.default_rng(536291)
    report=[]
    maximum=0.
    for dims in [(2,2,2,4),(3,2,4,6),(4,4,4,4)]:
        for mode in ["wilson","stack"]:
            lat=Lattice(dims,mode)
            q=unit(rng.normal(size=(lat.size,4)))
            v=lat.scores(q)
            a,b,c=v
            pairs=[(lat.scores(q,True),v),(lat.scores(lat.gauge(q,rng)),v),
                   (lat.scores(lat.permute(q,True)),[a+b+c,-b,-c]),
                   (lat.scores(lat.permute(q,False)),[a,c,b])]
            for actual,expected in pairs:
                maximum=max(maximum,float(np.max(abs(actual-np.array(expected)))))
            for i in rng.choice(lat.size,min(100,lat.size),replace=False):
                s,t=rng.uniform(size=2)
                x=q.copy()
                x[i]=unit(rng.normal(size=4))
                actual=(lat.scores(x,True)-v)@np.array([1,s,t])
                expected=lat.field(q,i,s,t)@(x[i]-q[i])
                maximum=max(maximum,abs(float(actual-expected)))
            report.append(dict(dims=dims,mode=mode,links=lat.size,faces=len(lat.faces),
                               colors=len(lat.colors),max_degree=lat.maxdeg))
    check(maximum<1.e-10,"identity failed")
    return dict(status="PASS",max_absolute_error=maximum,geometries=report)


if __name__=="__main__":
    print(json.dumps(verify(),indent=2))
