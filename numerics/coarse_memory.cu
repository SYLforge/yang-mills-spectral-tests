// Evaluate on a copy. This minimization is never a sampling transition.
extern "C" __global__ void chill(Q *q,int L,int M,int n,int m,int parity) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M;
    if(i>=n*V/2) return;
    int c=i/(V/2),y=2*(i%(V/2));
    int x=y+((parity+y/L+y/(L*L)+y/(L*L*L))&1);
    Q h=column_staple(q+c*V,x,m,L,M,V*n);
    if(dot(h,h)>1.e-24) q[(m*n+c)*V+x]=unitq(h);
}

__device__ __forceinline__ Q oriented(const Q *q,int &x,int m,int s,
                                      int L,int M,int W) {
    int y=translate_site(x,m,L,M,s);
    Q z=s>0?q[x+m*W]:star(q[y+m*W]);
    x=y;
    return z;
}

__device__ Q leaf(const Q *q,int x,int a,int b,int s,int t,
                   int L,int M,int W) {
    Q z=oriented(q,x,a,s,L,M,W);
    z=prod(z,oriented(q,x,b,t,L,M,W));
    z=prod(z,oriented(q,x,a,-s,L,M,W));
    return prod(z,oriented(q,x,b,-t,L,M,W));
}

extern "C" __global__ void diagnostic(const Q *q,Q *out,int L,int M,int n) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M;
    if(i>=n*V) return;
    int c=i/V,x=i%V;
    q+=c*V;
    Q f[6];
    Real h=0.,h2=0.;
    int j=0;
    for(int a=0;a<4;a++) for(int b=a+1;b<4;b++){
        Q z=make_double4(0.,0.,0.,0.);
        for(int s=-1;s<=1;s+=2) for(int t=-1;t<=1;t+=2){
            Q u=leaf(q,x,a,b,s,t,L,M,n*V);
            if(s==1 && t==1) h+=1.-u.x;
            z=madd(u,.25*s*t,z);
        }
        z.x=0.;
        h2+=.5*dot(z,z);
        f[j++]=z;
    }
    Real d=dot(f[0],f[5])-dot(f[1],f[4])+dot(f[2],f[3]);
    // Wilson sum, clover energy, orientation pairing, absolute pairing.
    out[i]=make_double4(h,h2,d,fabs(d));
}
