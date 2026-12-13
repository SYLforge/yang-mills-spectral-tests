// Rectangular four-torus. Coordinates x,y,z have period L and t has period M.
// Appended to heatbath.cu, reusing only the quaternion and random routines.
__device__ __forceinline__ int translate_site(int x,int m,int L,int M,int j) {
    int stride=m==0 ? 1 : m==1 ? L : m==2 ? L*L : L*L*L;
    int d=m<3 ? L : M;
    int y=(x/stride)%d;
    return x+stride*(j+(y+j<0 ? d : y+j>=d ? -d : 0));
}

__device__ Q column_staple(const Q *q,int x,int m,int L,int M,int stride) {
    int y=translate_site(x,m,L,M,1);
    Q b=make_double4(0.,0.,0.,0.);
    for(int k=0;k<4;k++) if(k!=m) {
        int x1=translate_site(x,k,L,M,1), x0=translate_site(x,k,L,M,-1);
        int y0=translate_site(y,k,L,M,-1);
        const Q *p=q+k*stride;
        b=madd(prod(prod(p[x],q[m*stride+x1]),star(p[y])),1.,b);
        b=madd(prod(prod(star(p[x0]),q[m*stride+x0]),p[y0]),1.,b);
    }
    return b;
}

extern "C" __global__ void column_begin(Q *q,int L,int M,int n,U64 seed) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M;
    if(i>=n*V*4) return;
    int x=i%V,c=(i/V)%n,m=i/(n*V);
    Draws gen(seed,x+m*V,c,0);
    if(c<n/3) q[i]=make_double4(1.,0.,0.,0.);
    else if(c<2*n/3) {
        Real a=(.83+.47*m)/(m<3 ? L : M);
        q[i]=make_double4(cos(a),sin(a),0.,0.);
    } else q[i]=haar(gen);
}

extern "C" __global__ void column_move(Q *q,int L,int M,int n,Real beta,
                         int m,int parity,int micro,U64 seed,U32 step) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M;
    if(i>=n*(V/2)) return;
    int c=i/(V/2), y=2*(i%(V/2));
    int x=y+((parity+y/L+y/(L*L)+y/(L*L*L))&1);
    Q h=column_staple(q+c*V,x,m,L,M,V*n);
    Q *p=q+(m*n+c)*V+x;
    if(micro) {
        Real r=dot(h,h);
        if(r>1.e-24) *p=unitq(madd(h,2.*dot(*p,h)/r,scale(*p,-1.)));
    } else {
        Draws gen(seed,x+m*V,c,step);
        *p=local(gen,scale(h,beta));
    }
}

extern "C" __global__ void column_force(const Q *q,Q *b,int L,int M,int n) {
    int i=blockIdx.x*blockDim.x+threadIdx.x, V=L*L*L*M;
    if(i>=n*V*4) return;
    b[i]=column_staple(q+((i/V)%n)*V,i%V,i/(n*V),L,M,V*n);
}

extern "C" __global__ void column_double(const Q *a,Q *b,int L,int M,int n,int k) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M;
    if(i>=n*V) return;
    int y=(i/V)*V+translate_site(i%V,3,L,M,k);
    b[i]=prod(a[i],a[y]);
}

__device__ Q column_rectangle(const Q *q,const Q *a,int x,int m,int L,int M,
                              int k,int orientation) {
    int e=translate_site(x,m,L,M,orientation);
    int from=orientation==1 ? x : e;
    int to=translate_site(from,3,L,M,k);
    Q u=orientation==1 ? q[from] : star(q[from]);
    Q v=orientation==1 ? q[to] : star(q[to]);
    return prod(prod(u,a[e]),star(prod(a[x],v)));
}

extern "C" __global__ void columns_read(const Q *q,const Q *a,Q *out,int L,int M,
                                       int n,int k) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M;
    if(i>=n*V*2) return;
    int c=(i/V)%n;
    out[i]=column_rectangle(q+c*V,a+c*V,i%V,0,L,M,k,i>=n*V ? -1 : 1);
}
