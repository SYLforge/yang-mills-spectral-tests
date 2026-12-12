// Double-precision heatbath for signed quaternion plaquettes.
// Independent counter stream per (seed, sweep, chain, link) using Philox4x32-10.
// The four real components of q are (real, i, j, k).
using Real = double;
using Q = double4;
using U32 = unsigned int;
using U64 = unsigned long long;
static constexpr Real TAU = 6.283185307179586476925286766559;

__device__ __forceinline__ uint4 philox(uint4 v,U32 a,U32 b) {
    for (int k=0;k<10;k++) {
        U32 lo0=0xD2511F53u*v.x,hi0=__umulhi(0xD2511F53u,v.x);
        U32 lo2=0xCD9E8D57u*v.z,hi2=__umulhi(0xCD9E8D57u,v.z);
        v=make_uint4(hi2^v.y^a,lo2,hi0^v.w^b,lo0);
        a+=0x9E3779B9u;
        b+=0xBB67AE85u;
    }
    return v;
}

struct Draws {
    U32 block,link,chain,sweep,key0,key1,pos;
    uint4 v;
    __device__ Draws(U64 key,U32 l,U32 c,U32 it)
        :block(0),link(l),chain(c),sweep(it),key0(U32(key)),key1(U32(key>>32)),pos(4) {}
    __device__ __forceinline__ Real get() {
        if(pos>=4) {
            v=philox(make_uint4(block++,link,chain,sweep),key0,key1);
            pos=0;
        }
        U32 u=pos==0?v.x:(pos==1?v.y:(pos==2?v.z:v.w));
        pos++;
        return (Real(u)+0.5)*2.3283064365386962890625e-10;
    }
};

__device__ __forceinline__ Q prod(Q a,Q b) {
    return make_double4(a.x*b.x-a.y*b.y-a.z*b.z-a.w*b.w,
                        a.x*b.y+a.y*b.x+a.z*b.w-a.w*b.z,
                        a.x*b.z-a.y*b.w+a.z*b.x+a.w*b.y,
                        a.x*b.w+a.y*b.z-a.z*b.y+a.w*b.x);
}
__device__ __forceinline__ Q star(Q x) {return make_double4(x.x,-x.y,-x.z,-x.w);}
__device__ __forceinline__ Real dot(Q a,Q b) {return a.x*b.x+a.y*b.y+a.z*b.z+a.w*b.w;}
__device__ __forceinline__ Q scale(Q a,Real b) {
    return make_double4(a.x*b,a.y*b,a.z*b,a.w*b);
}
__device__ __forceinline__ Q madd(Q a,Real b,Q c) {
    return make_double4(a.x*b+c.x,a.y*b+c.y,a.z*b+c.z,a.w*b+c.w);
}
__device__ __forceinline__ Q unitq(Q a) {return scale(a,rsqrt(dot(a,a)));}
__device__ __forceinline__ Q getlink(const Q *q,int id,int n,int c) {
    Q v=q[(abs(id)-1)*n+c];
    return id<0?star(v):v;
}

__device__ Q haar(Draws& r) {
    Real u=r.get(),a,b,c,d;
    sincos(TAU*r.get(),&a,&b);
    sincos(TAU*r.get(),&c,&d);
    Real s=sqrt(u),t=sqrt(1.-u);
    return make_double4(s*a,s*b,t*c,t*d);
}

__device__ Q local(Draws& r,Q h) {
    // Haar measure tilted by exp(h dot q). The first-coordinate marginal is
    // proportional to sqrt(1-x*x) exp(k*x), k=|h|.
    Real k=sqrt(dot(h,h));
    if(k==0.) return haar(r);
    Q v;
    if(k<1.) {
        do {v=haar(r);} while(log(r.get())>k*(v.x-1.));
    } else {
        Real y;
        for (;;) {
            Real c=cos(TAU*r.get());
            Real a=-log(r.get());
            Real b=-log(r.get());
            y=(a+b*c*c)/k;  // Gamma(3/2, rate k)
            Real test=r.get();
            if(test*test<=1.-0.5*y) break;
        }
        Real rad=sqrt(y*(2.-y)),z=2.*r.get()-1.,cs,sn;
        sincos(TAU*r.get(),&sn,&cs);
        Real plane=rad*sqrt(1.-z*z);
        v=make_double4(1.-y,rad*z,plane*cs,plane*sn);
    }
    return unitq(prod(scale(h,1./k),v));
}

extern "C" __global__ void start(Q *q,int nlinks,int n,int per_ensemble,U64 seed) {
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    if(id>=nlinks*n) return;
    int c=id%n,l=id/n;
    Draws r(seed,l,c,0);
    q[id]=(c%per_ensemble)<per_ensemble/2?haar(r):make_double4(1.,0.,0.,0.);
}

__device__ __forceinline__ Q field(const Q *q,const int4 *st,int l,int c,int n,
                                   const int *coef,int maxdeg,Real beta,Real s,Real t) {
    Q h=make_double4(0.,0.,0.,0.);
    for(int k=0;k<maxdeg;k++) {
        int4 row=st[l*maxdeg+k];
        if(row.w==0) break;
        const int *pw=coef+3*(abs(row.w)-1);
        Real factor=beta*(pw[0]+pw[1]*s+pw[2]*t);
        if(factor==0.) continue;
        Q a=getlink(q,row.x,n,c),b=getlink(q,row.y,n,c),d=getlink(q,row.z,n,c);
        Q v=prod(prod(a,b),d);
        h=madd(row.w>0?star(v):v,factor,h);
    }
    return h;
}

extern "C" __global__ void update(Q *q,const int4 *st,const int *ids,const int *coef,
                                 const Real *pars,int count,int n,int batch,int maxdeg,
                                 U64 seed,U32 step,int micro) {
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    if(id>=count*n) return;
    int l=ids[id/n],c=id%n;
    const Real *p=pars+3*(c/batch);
    Q h=field(q,st,l,c,n,coef,maxdeg,p[0],p[1],p[2]);
    if(micro) {
        Real r=dot(h,h);
        if(r>1.e-28) {
            Q a=q[l*n+c];
            q[l*n+c]=unitq(madd(h,2.*dot(a,h)/r,scale(a,-1.)));
        }
    } else {
        Draws rng(seed,l,c,step);
        q[l*n+c]=local(rng,h);
    }
}

extern "C" __global__ void measure(const Q *q,const int4 *faces,const int *coef,
                                  Real *out,int nf,int n,int tiles) {
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    if(id>=tiles*n) return;
    int i=id/n,c=id%n;
    Real base=0.,a=0.,b=0.;
    for(int j=i;j<nf;j+=tiles) {
        int4 r=faces[j];
        Q left=prod(getlink(q,r.x,n,c),getlink(q,r.y,n,c));
        Q right=prod(getlink(q,r.z,n,c),getlink(q,r.w,n,c));
        Real v=dot(left,star(right));
        base+=coef[3*j]*v;
        a+=coef[3*j+1]*v;
        b+=coef[3*j+2]*v;
    }
    out[id]=base;
    out[tiles*n+id]=a;
    out[2*tiles*n+id]=b;
}

extern "C" __global__ void probes(const Q *q,const int4 *st,const int *coef,
                                Q *f,int nc,int nlinks,int maxdeg) {
    int l=blockIdx.x*blockDim.x+threadIdx.x;
    if(l<nlinks) f[l]=field(q,st,l,0,nc,coef,maxdeg,2.3,0.24,0.51);
}

extern "C" __global__ void density_samples(const Real *k,Q *out,int nk,int n,U64 seed) {
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    if(id>=nk*n) return;
    Draws r(seed,id/n,id%n,1);
    out[id]=local(r,make_double4(k[id/n],0.,0.,0.));
}
extern "C" __global__ void random_reference(uint4 *out) {
    out[0]=philox(make_uint4(0,0,0,0),0,0);
}

extern "C" __global__ void layers(const Q *q,const int4 *faces,Real *out,int nf,int n,int nt) {
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    if(id>=nt*n) return;
    int layer=id/n,c=id%n;
    Real value=0.;
    for(int j=0;j<nf;j++) {
        int4 r=faces[layer*nf+j];
        Q left=prod(getlink(q,r.x,n,c),getlink(q,r.y,n,c));
        Q right=prod(getlink(q,r.z,n,c),getlink(q,r.w,n,c));
        value+=dot(left,star(right));
    }
    out[id]=value;
}

// Adjacent replica exchange on disjoint pairs. All exchanges preserve the
// index inside a batch so that whole ladders remain independent.
extern "C" __global__ void swap_test(const Real *scores,const Real *pars,
                                    int *mask,int *totals,int *labels,
                                    int n,int batch,int parity,int pairs,U64 seed,U32 sweep) {
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    if(id>=pairs*batch) return;
    int j=2*(id/batch)+parity,lo=j*batch+(id%batch),hi=lo+batch;
    const Real *p=pars+3*j;
    Real d=(p[3]-p[0])*(scores[lo]-scores[hi]);
    d+=(p[3]*p[4]-p[0]*p[1])*(scores[n+lo]-scores[n+hi]);
    d+=(p[3]*p[5]-p[0]*p[2])*(scores[2*n+lo]-scores[2*n+hi]);
    Draws r(seed,0xffffffffu,lo,sweep);
    int ok=log(r.get())<d;
    mask[id]=ok;
    if(ok) {
        totals[lo]+=1;
        int tmp=labels[lo];
        labels[lo]=labels[hi];
        labels[hi]=tmp;
    }
}

extern "C" __global__ void swap_states(Q *q,const int *mask,int n,int batch,
                                      int parity,int pairs,int nlinks) {
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    int span=pairs*batch;
    if(id>=span*nlinks || !mask[id%span]) return;
    int l=id/span,group=2*((id%span)/batch)+parity;
    int lo=l*n+group*batch+id%batch;
    Q tmp=q[lo];
    q[lo]=q[lo+batch];
    q[lo+batch]=tmp;
}
