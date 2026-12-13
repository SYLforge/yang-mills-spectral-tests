// Append after heatbath.cu and columns.cu. One free temporal cube at every t.
// Spatial links and the complement of each cube stay unchanged throughout a run.
__device__ __forceinline__ int cube_site(int i,int L,int M,int R,int& p) {
    int b=2*R+1, a=L/2;
    int x=i%b-R,y=i/b%b-R,z=i/(b*b)%b-R;
    p=(x+y+z+3*R)&1;
    return a+x+L*(a+y+L*(a+z+L*((i/(b*b*b))%M)));
}

__device__ __forceinline__ Q step_link(const Q *q,int x,int d,int j,int L,int M,int u) {
    const Q *space=q+u*d;
    return j>0 ? space[x] : star(space[translate_site(x,d,L,M,-1)]);
}

extern "C" __global__ void replica_move(const Q *q,Q *v,int L,int M,int n,int R,
                         Real beta,int parity,int micro,U64 seed,U32 step) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M,b=2*R+1,b3=b*b*b;
    if(i>=n*M*b3) return;
    int p,x=cube_site(i,L,M,R,p), c=i/(M*b3);
    if(p!=parity) return;
    Q h=make_double4(0.,0.,0.,0.);
    int top=translate_site(x,3,L,M,1);
    for(int d=0;d<3;d++) for(int j=-1;j<=1;j+=2) {
        Q A=step_link(q+c*V,x,d,j,L,M,V*n);
        Q B=step_link(q+c*V,top,d,j,L,M,V*n);
        Q k=v[c*V+translate_site(x,d,L,M,j)];
        h=madd(prod(prod(A,k),star(B)),1.,h);
    }
    Q *k=v+c*V+x;
    if(micro) {
        Real r=dot(h,h);
        if(r>1.e-24) *k=unitq(madd(h,2.*dot(*k,h)/r,scale(*k,-1.)));
    } else {
        Draws gen(seed,x,c,step);
        *k=local(gen,scale(h,beta));
    }
}

extern "C" __global__ void replica_frame(const Q *q,Q *u,int L,int M,int n,int R) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M,b=2*R+1,b3=b*b*b;
    if(i>=n*M*b3) return;
    int p,y=cube_site(i,L,M,R,p),c=i/(M*b3),t=y/(L*L*L),a=L/2;
    int x=a+L*(a+L*(a+L*t));
    Q h=make_double4(1.,0.,0.,0.);
    for(int d=0,s=1;d<3;d++,s*=L) {
        int dist=(y/s)%L-a;
        int j=dist>0 ? 1 : -1;
        for(int l=0;l<abs(dist);l++) {
            h=prod(h,step_link(q+c*V,x,d,j,L,M,V*n));
            x+=s*j;
        }
    }
    u[i]=h;
}

extern "C" __global__ void replica_score(const Q *q,const Q *v,const Q *u,
                        const Real *g,Q *out,int L,int M,int n,int R) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M,b=2*R+1,b3=b*b*b;
    if(i>=n*M*b3) return;
    int p,x=cube_site(i,L,M,R,p), c=i/(M*b3), top=translate_site(x,3,L,M,1);
    Q k=v[c*V+x],h=make_double4(0.,0.,0.,0.),f=u[i],fk=prod(f,k);
    Real a=g[i%b3],ell=0.;
    for(int d=0,s=1;d<3;d++,s*=b) for(int j=-1;j<=1;j+=2) {
        Q A=step_link(q+c*V,x,d,j,L,M,V*n);
        Q B=step_link(q+c*V,top,d,j,L,M,V*n);
        Q l=v[c*V+translate_site(x,d,L,M,j)], w=prod(l,star(B)),z=prod(A,w);
        h=madd(z,1.,h);
        Real r=dot(k,z);
        ell+=a*a*(r-1.);
        int bpos=(i/s)%b+j;
        if(bpos>=0 && bpos<b) {
            int m=i+s*j;
            Q other=u[m];
            Real cross=4.*dot(prod(f,A),other)*dot(fk,prod(other,w))-r;
            ell-=a*g[m%b3]*(cross/3.-1.);
        }
    }
    Q y=prod(prod(f,prod(k,star(h))),star(f));
    out[i]=make_double4(ell,a*y.y,a*y.z,a*y.w);
}
