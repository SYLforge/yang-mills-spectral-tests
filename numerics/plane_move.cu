// Appended to heatbath.cu and periodic_loops.cu.
// A plane is the set of positive m-links with a fixed source coordinate m.
// Its axes are functions only of transverse links. The kinetic normalization
// below is unchanged by every proposal in the selected direction.
__device__ __forceinline__ int plane_site(int i,int l,int m,int L) {
    int stride = m==0 ? 1 : (m==1 ? L : (m==2 ? L*L : L*L*L));
    int n=i/stride;
    return i+(l+(L-1)*n)*stride;
}
__device__ __forceinline__ Q adjoint_vec(Q g,Q v) {
    Q t=prod(prod(g,v),star(g));
    t.x=0.;
    return t;
}
extern "C" __global__ void plane_initial(const Q *q,Q *v,int L,int nc,int axis) {
    int i=blockIdx.x*blockDim.x+threadIdx.x, V=L*L*L*L;
    if(i>=nc*V) return;
    Q z=straight_at(q+(axis*nc+i/V)*V,i%V,axis,L,L);
    z.x=0.;
    v[i]=z;
}
extern "C" __global__ void plane_average(const Q *q,const Q *src,Q *dst,int L,int nc,int m) {
    int id=blockIdx.x*blockDim.x+threadIdx.x, V=L*L*L*L;
    if(id>=nc*V) return;
    int x=id%V,c=id/V;
    Q t=scale(src[id],.25);
    for (int n=0;n<4;n++) if(n!=m) {
        const Q *a=q+(n*nc+c)*V;
        int y=move_site(x,n,L,1), b=move_site(x,n,L,-1);
        t=madd(adjoint_vec(a[x],src[c*V+y]),.125,t);
        t=madd(adjoint_vec(star(a[b]),src[c*V+b]),.125,t);
    }
    t.x=0.;
    dst[id]=t;
}
__device__ __forceinline__ Real blocksum(Real num) {
    __shared__ Real values[128];
    int i=threadIdx.x;
    values[i]=num;
    __syncthreads();
    for(int size=64;size>0;size>>=1) {
        if(i<size) values[i]+=values[i+size];
        __syncthreads();
    }
    return values[0];
}
extern "C" __global__ void plane_energy(const Q *q,const Q *v,Real *out,int L,int nc,int m) {
    int id=blockIdx.y, c=id/L, l=id%L, V=L*L*L*L;
    int i=128*blockIdx.x+threadIdx.x;
    Real s=0.;
    if(i<V/L) {
        int x=plane_site(i,l,m,L);
        for(int n=0;n<4;n++) if(n!=m) {
            int y=move_site(x,n,L,1);
            Q d=madd(adjoint_vec(q[(nc*n+c)*V+x],v[c*V+y]),-1.,v[c*V+x]);
            s+=dot(d,d);
        }
    }
    s=blocksum(s);
    if(threadIdx.x==0) out[id*gridDim.x+blockIdx.x]=s;
}
extern "C" __global__ void plane_noise(const Real *energy,Real *angle,Real *logu,
                                      int L,int nc,Real beta,Real width,U64 seed,U32 step) {
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    if(id>=L*nc) return;
    Draws rng(seed,id%L,id/L,step);
    Real e=energy[id];
    Real z=sqrt(-2.*log(rng.get()))*cos(TAU*rng.get());
    angle[id]=e>1.e-24?z*width*rsqrt(beta*e):0.;
    logu[id]=log(rng.get());
}
extern "C" __global__ void plane_trial(const Q *q,const Q *v,const Real *angle,Q *alt,
                                      int L,int nc,int m) {
    int id=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*L;
    if(id>=nc*V) return;
    int x=id%V, stride=m==0?1:(m==1?L:(m==2?L*L:L*L*L));
    int l=(x/stride)%L;
    Q a=v[id],b=q[m*nc*V+id];
    Real mag=sqrt(dot(a,a));
    if(mag==0.) {alt[id]=b;return;}
    Real co,si;
    sincos(angle[(id/V)*L+l]*mag,&si,&co);
    Q t=scale(a,si/mag);
    t.x=co;
    alt[id]=unitq(prod(t,b));
}
extern "C" __global__ void plane_change(const Q *q,const Q *alt,Real *out,
                                       int L,int nc,int m,Real beta) {
    int id=blockIdx.y,c=id/L,l=id%L,V=L*L*L*L;
    int i=128*blockIdx.x+threadIdx.x;
    Real s=0.;
    if(i<V/L) {
        int x=plane_site(i,l,m,L);
        int xm=move_site(x,m,L,1);
        const Q *old=q+(m*nc+c)*V,*u=alt+c*V;
        for(int n=0;n<4;n++) if(n!=m) {
            const Q *a=q+(n*nc+c)*V;
            int y=move_site(x,n,L,1);
            Q left=prod(old[x],a[xm]),right=prod(a[x],old[y]);
            Q newleft=prod(u[x],a[xm]),newright=prod(a[x],u[y]);
            s+=dot(newleft,newright)-dot(left,right);
        }
    }
    s=blocksum(s);
    if(threadIdx.x==0) out[id*gridDim.x+blockIdx.x]=s*beta;
}
extern "C" __global__ void plane_accept(Q *q,const Q *alt,const Real *ratio,
                                       const Real *logu,int *counter,int L,int nc,int m) {
    int id=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*L;
    if(id>=nc*V) return;
    int x=id%V,stride=m==0?1:(m==1?L:(m==2?L*L:L*L*L));
    int l=(x/stride)%L, p=(id/V)*L+l;
    if(logu[p]<ratio[p]) {
        q[m*nc*V+id]=alt[id];
        if(x==l*stride) counter[p]+=1;
    }
}
extern "C" __global__ void line_measure(const Q *q,Real *values,int L,int nc) {
    int id=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*L;
    if(id>=4*nc*V/L) return;
    int c=id/(V/L),m=c/nc;
    int x=plane_site(id%(V/L),0,m,L);
    Real a=straight_at(q+c*V,x,m,L,L).x;
    values[id]=1.-fabs(a);
}
