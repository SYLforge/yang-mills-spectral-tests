// This kernel uses the same layout and one-site operations as tube_replica.cu.
// Rows are (chain and time index, last active step, first parity).
extern "C" __global__ void gap_move(const Q *q,Q *v,int L,int M,int n,int R,
                         Real beta,const int *rows,int active,int endpoints,
                         U64 seed,U32 step) {
    int j=blockIdx.x*blockDim.x+threadIdx.x,V=L*L*L*M,b=2*R+1,b3=b*b*b;
    if(j>=active*b3) return;
    const int *r=rows+3*(j/b3);
    int i=r[0]*b3+j%b3;
    int p,x=cube_site(i,L,M,R,p), c=r[0]/M;
    if(p!=((r[2]+step-1)&1)) return;
    Q h=make_double4(0.,0.,0.,0.);
    int top=translate_site(x,3,L,M,1);
    for(int d=0;d<3;d++) for(int a=-1;a<=1;a+=2) {
        Q A=step_link(q+c*V,x,d,a,L,M,V*n);
        Q B=step_link(q+c*V,top,d,a,L,M,V*n);
        Q k=v[c*V+translate_site(x,d,L,M,a)];
        h=madd(prod(prod(A,k),star(B)),1.,h);
    }
    Q *u=v+c*V+x;
    if(endpoints && (step==1 || step==r[1])) {
        Draws gen(seed,x,c,step);
        *u=local(gen,scale(h,beta));
    } else {
        Real t=dot(h,h);
        if(t>1.e-24) *u=unitq(madd(h,2.*dot(*u,h)/t,scale(*u,-1.)));
    }
}
