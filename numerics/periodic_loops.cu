// Appended to heatbath.cu. All grids have even side. Sites use x fastest.
// Layout is direction, chain, site. The temporal links are updated too.
__device__ __forceinline__ int move_site(int x, int mu, int L, int inc) {
    int stride = mu==0 ? 1 : (mu==1 ? L : (mu==2 ? L*L : L*L*L));
    int c=(x/stride)%L, p=c+inc;
    int shift = p<0 ? inc+L : (p>=L ? inc-L : inc);
    return x+stride*shift;
}
__device__ __forceinline__ Q staple_at(const Q *q, int x, int m, int L, int stride) {
    Q h=make_double4(0.,0.,0.,0.);
    int y=move_site(x,m,L,1);
    for (int n=0;n<4;n++) if(n!=m) {
        const Q *a=q+n*stride;
        const Q *b=q+m*stride;
        int xp=move_site(x,n,L,1), xm=move_site(x,n,L,-1);
        int ym=move_site(y,n,L,-1);
        Q up=prod(prod(a[x],b[xp]),star(a[y]));
        Q down=prod(prod(star(a[xm]),b[xm]),a[ym]);
        h=madd(up,1.,madd(down,1.,h));
    }
    return h;
}
extern "C" __global__ void flat_start(Q *q,int L,int chains,U64 seed) {
    int V=L*L*L*L;
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    if(id>=4*V*chains) return;
    int site=id%V, chain=(id/V)%chains, dir=id/(V*chains);
    Draws gen(seed,site+dir*V,chain,0);
    if(chain<chains/3) q[id]=make_double4(1.,0.,0.,0.);
    else if(chain<2*chains/3) {
        Real a=(.62+dir*.36)/L;
        q[id]=make_double4(cos(a),sin(a),0.,0.);
    } else q[id]=haar(gen);
}
extern "C" __global__ void flat_step(Q *q,int L,int chains,Real beta,int m,
                                    int parity,int micro,U64 seed,U32 step) {
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    int V=L*L*L*L;
    if(id>=(V/2)*chains) return;
    int c=id/(V/2), i=2*(id%(V/2));
    int x=i+((parity+(i/L)+(i/(L*L))+(i/(L*L*L)))&1);
    Q h=staple_at(q+c*V,x,m,L,V*chains);
    Q *link=q+(m*chains+c)*V+x;
    if(micro) {
        Real r=dot(h,h);
        if(r>1.e-24) {
            Q a=*link;
            *link=unitq(madd(h,2.*dot(a,h)/r,scale(a,-1.)));
        }
    } else {
        Draws gen(seed,x+m*V,c,step);
        *link=local(gen,scale(h,beta));
    }
}
extern "C" __global__ void flat_field(const Q *q,Q *out,int L,int chains) {
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    int V=L*L*L*L;
    if(id>=4*V*chains) return;
    int c=(id/V)%chains;
    out[id]=staple_at(q+c*V,id%V,id/(V*chains),L,V*chains);
}
__device__ __forceinline__ Q straight_at(const Q *q,int x,int m,int L,int r) {
    Q a=q[x];
    for (int j=1;j<r;j++) {
        x=move_site(x,m,L,1);
        a=prod(a,q[x]);
    }
    return a;
}
extern "C" __global__ void rectangles(const Q *q,Real *out,const int2 *shapes,
                                      int L,int chains,int count) {
    int id=blockIdx.x*blockDim.x+threadIdx.x, V=L*L*L*L;
    if(id>=V*chains*count) return;
    int x=id%V, c=(id/V)%chains;
    int2 sz=shapes[id/(V*chains)];
    Real sum=0., sum2=0.;
    for(int m=0;m<4;m++) for(int n=m+1;n<4;n++) {
        const Q *a=q+(m*chains+c)*V;
        const Q *b=q+(n*chains+c)*V;
        Q left=prod(straight_at(a,x,m,L,sz.x),
                    straight_at(b,move_site(x,m,L,sz.x),n,L,sz.y));
        Q right=prod(straight_at(b,x,n,L,sz.y),
                     straight_at(a,move_site(x,n,L,sz.y),m,L,sz.x));
        Q diff=madd(right,-1.,left);
        Real d=.5*dot(diff,diff);
        sum+=d;
        sum2+=d*d;
    }
    out[id]=sum/6.;
    out[id+V*chains*count]=sum2/6.;
}
