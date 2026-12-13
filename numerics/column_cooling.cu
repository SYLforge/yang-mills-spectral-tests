// Diagnostics only. No cooled link is used in a production transition.
extern "C" __global__ void cool_pass(Q *q,int L,int M,int n,int m,int parity) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M;
    if(i>=n*(V/2)) return;
    int c=i/(V/2), y=2*(i%(V/2));
    int x=y+((parity+y/L+y/(L*L)+y/(L*L*L))&1);
    Q h=column_staple(q+c*V,x,m,L,M,V*n);
    if(dot(h,h)>1.e-24) q[(m*n+c)*V+x]=unitq(h);
}

__device__ Q advance(const Q *q,int &x,int d,int L,int M,int stride) {
    int i=abs(d)-1;
    if(d<0) x=translate_site(x,i,L,M,-1);
    Q z=q[i*stride+x];
    if(d>0) x=translate_site(x,i,L,M,1);
    return d>0 ? z : star(z);
}

__device__ Q cell_at(const Q *q,int x,int m,int j,int L,int M,int stride) {
    Q a=advance(q,x,m,L,M,stride);
    Q b=advance(q,x,j,L,M,stride);
    Q c=advance(q,x,-m,L,M,stride);
    Q d=advance(q,x,-j,L,M,stride);
    return prod(prod(a,b),prod(c,d));
}

extern "C" __global__ void clover_read(const Q *q,Real *out,int L,int M,int n) {
    int i=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M;
    if(i>=n*V) return;
    int count=0,x=i%V;
    q+=(i/V)*V;
    Real s=0.;
    Q v[6];
    for(int a=1;a<=4;a++) for(int b=a+1;b<=4;b++) {
        Q f=cell_at(q,x,a,b,L,M,V*n);
        s+=1.-f.x;
        f=madd(cell_at(q,x,b,-a,L,M,V*n),1.,f);
        f=madd(cell_at(q,x,-a,-b,L,M,V*n),1.,f);
        f=madd(cell_at(q,x,-b,a,L,M,V*n),1.,f);
        f.x=0.;
        v[count++]=scale(f,.25);
    }
    out[i]=s;
    out[n*V+i]=2.*(dot(v[0],v[5])-dot(v[1],v[4])+dot(v[2],v[3]))/(TAU*TAU);
}
