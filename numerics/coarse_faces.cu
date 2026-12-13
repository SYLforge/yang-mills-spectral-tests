// Include after heatbath.cu and columns.cu. Fields stored by chain then site.
// The array D stores transports from the current site TO the anchor.
extern "C" __global__ void coarse_return(const Q *q,Q *D,int L,int M,int n) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M;
    if(i>=n*V) return;
    int x=i%V,c=i/V;
    Q A=make_double4(1.,0.,0.,0.);
    for(int j=0;j<4;j++){
        int a=j==0?3:j-1;
        int step=a==0?1:a==1?L:a==2?L*L:L*L*L;
        int count=(x/step)%(a==3?M:L)-(a==3?0:L/2);
        const Q *u=q+(a*n+c)*V;
        if(count>0){
            for(int k=0;k<count;k++){
                x-=step;
                A=prod(A,star(u[x]));
            }
        }else{
            for(int k=0;k<-count;k++){
                A=prod(A,u[x]);
                x+=step;
            }
        }
    }
    D[i]=A;
}

extern "C" __global__ void coarse_axis(const Q *q,const Q *D,Q *out,
                                    int L,int M,int n,int a,int h) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M;
    if(i>=n*V) return;
    int x=i%V,c=i/V;
    const Q *u=q+(a*n+c)*V;
    const Q *v=D+c*V;
    Q A=make_double4(1.,0.,0.,0.),B=v[x];
    for(int k=1;k<h;k++){
        x=translate_site(x,a,L,M,-1);
        A=prod(A,star(u[x]));
        B=madd(prod(A,v[x]),1.,B);
    }
    out[i]=scale(B,1./h);
}

extern "C" __global__ void coarse_project(Q *D,int N) {
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i>=N) return;
    Q a=D[i];
    if(dot(a,a)<1.e-24) D[i]=make_double4(1.,0.,0.,0.);
    else D[i]=unitq(a);
}

__device__ __forceinline__ Q frame_link(const Q *D,const Q *q,int x,int k,int W,int L,int M){
    int y=translate_site(x,k,L,M,1);
    return prod(star(D[x]),prod(q[x+k*W],D[y]));
}

extern "C" __global__ void coarse_faces(const Q *q,const Q *D,const int *sites,
                                  Q *F,Q *C,int L,int M,int n,int k,int a,int b){
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M;
    if(i>=n*k) return;
    int x=sites[i%k],c=i/k;
    D+=c*V; q+=c*V;
    Q y=frame_link(D,q,x,a,V*n,L,M);
    Q z=frame_link(D,q,x,b,V*n,L,M);
    Q u=frame_link(D,q,translate_site(x,a,L,M,1),b,V*n,L,M);
    Q v=frame_link(D,q,translate_site(x,b,L,M,1),a,V*n,L,M);
    F[i]=prod(prod(y,u),star(prod(z,v)));
    // madd(x,b,y) is b*x+y, so form (y+u)-(z+v).
    C[i]=madd(madd(z,1.,v),-1.,madd(y,1.,u));
}
