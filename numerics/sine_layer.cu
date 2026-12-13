// Uses the quaternion helpers of heatbath.cu, columns.cu and tube_replica.cu.
// A frame at x transports from the central spatial vertex to x.
extern "C" __global__ void smooth_frame(const Q *q,const Q *f,Q *g,
                                        int L,int M,int n,int R) {
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    int b=2*R+1,m=b*b*b,V=L*L*L*M;
    if(i>=n*M*m) return;
    int z,x=cube_site(i,L,M,R,z),c=i/(M*m);
    Q h=scale(f[i],6.);
    for(int d=0,s=1;d<3;d++,s*=b) for(int k=-1;k<=1;k+=2) {
        int v=(i/s)%b+k;
        if(v<0 || v>=b) continue;
        Q a=step_link(q+c*V,x,d,k,L,M,V*n);
        h=madd(prod(f[i+k*s],star(a)),1.,h);
    }
    g[i]=dot(h,h)>1.e-20 ? unitq(h) : f[i];
}

extern "C" __global__ void relative_color(const Q *u,const Q *v,const Q *f,Q *out,
                                           int L,int M,int n,int R) {
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    int b=2*R+1,m=b*b*b,V=L*L*L*M;
    if(i>=n*M*m) return;
    int z,x=cube_site(i,L,M,R,z)+V*(i/(M*m));
    Q d=prod(u[x],star(v[x]));
    out[i]=prod(prod(f[i],d),star(f[i]));
}
