// Append to heatbath.cu and columns.cu. All inputs to this kernel are spatial
// except the stride M determining the number of slices. The hidden axial link
// used to score a prediction is never read in this kernel.
__device__ __forceinline__ Q align_face(const Q *q,int x,int i,int j,
                                          int L,int M,int size) {
    int y=translate_site(x,i,L,M,1),z=translate_site(x,j,L,M,1);
    Q a=prod(q[i*size+x],q[j*size+y]);
    Q b=prod(q[j*size+x],q[i*size+z]);
    return prod(a,star(b));
}

extern "C" __global__ void align_pairs(const Q *q,const int *origin,
                              double *out,int L,int M,int chains,int samples,int b) {
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    int V=L*L*L*M,b3=b*b*b,n=chains*samples;
    if(id>=n*b3) return;
    int c=(id/b3)/samples, x=origin[id/b3];
    int y=translate_site(x,3,L,M,1), size=V*chains;
    q+=V*c;
    Q u=make_double4(1.,0.,0.,0.),v=u;
    int a=id%b3;
    for(int d=0;d<3;d++,a/=b) {
        for(int k=0;k<a%b;k++) {
            u=prod(u,q[d*size+x]);
            v=prod(v,q[d*size+y]);
            x=translate_site(x,d,L,M,1);
            y=translate_site(y,d,L,M,1);
        }
    }
    double m[9]={0.,0.,0.,0.,0.,0.,0.,0.,0.};
    for(int i=0;i<3;i++) for(int j=i+1;j<3;j++) {
        Q f=prod(prod(u,align_face(q,x,i,j,L,M,size)),star(u));
        Q g=prod(prod(v,align_face(q,y,i,j,L,M,size)),star(v));
        m[0]+=f.y*g.y; m[1]+=f.y*g.z; m[2]+=f.y*g.w;
        m[3]+=f.z*g.y; m[4]+=f.z*g.z; m[5]+=f.z*g.w;
        m[6]+=f.w*g.y; m[7]+=f.w*g.z; m[8]+=f.w*g.w;
    }
    #pragma unroll
    for(int j=0;j<9;j++) out[id*9+j]=m[j];
}
