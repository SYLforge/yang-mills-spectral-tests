// Appended to heatbath.cu. S is the crossed minus ordinary plaquette sum.
// Each seam square has two temporal links. In the derivative at one link
// the full dot product with its staple contributes, with no factor of 1/2.
extern "C" __global__ void seam_control(const Q *q,const int4 *st,const int *ids,
                            const Real *pars,Real *out,int nlink,int n,int batch,
                            int maxdeg,int tiles) {
    int index=blockIdx.x*blockDim.x+threadIdx.x;
    if(index>=2*tiles*n) return;
    int c=index%n,tile=(index/n)%tiles,group=index/(n*tiles);
    const Real *p=pars+3*(c/batch);
    Real scale=p[0]*(group?p[1]:1.-p[1]);
    Real sign=group?1.:-1.;
    Real score=0.,drift=0.,moment=0.,weighted=0.,gamma=0.;
    for(int j=tile;j<nlink;j+=tiles) {
        int l=ids[j+group*nlink];
        Q h=make_double4(0.,0.,0.,0.);
        for(int k=0;k<maxdeg;k++) {
            int4 z=st[l*maxdeg+k];
            if(z.w==0) break;
            Q b=prod(prod(getlink(q,z.x,n,c),getlink(q,z.y,n,c)),
                     getlink(q,z.z,n,c));
            h=madd(z.w>0?star(b):b,1.,h);
        }
        Real v=dot(q[l*n+c],h),k2=dot(h,h);
        Real g=k2-v*v;
        Real d=-3.*v+scale*g;
        score+=0.5*sign*v;
        drift+=sign*d;
        moment+=sign*(d*v+g);
        weighted+=sign*d*k2;
        gamma+=g;
    }
    int step=2*tiles*n;
    out[index]=score;
    out[index+step]=drift;
    out[index+2*step]=moment;
    out[index+3*step]=weighted;
    out[index+4*step]=gamma;
}

// Spatial links at the two cuts. h is the actual conditional field,
// f the derivative of the unscaled score in the ambient quaternion space.
extern "C" __global__ void spatial_control(const Q *q,const int4 *st,const int *ids,
                            const int *coef,const Real *pars,Real *out,int nlink,
                            int n,int batch,int maxdeg,int tiles) {
    int index=blockIdx.x*blockDim.x+threadIdx.x;
    if(index>=tiles*n) return;
    int c=index%n,tile=index/n;
    const Real *p=pars+3*(c/batch);
    Real score=0.,drift=0.,gamma=0.;
    for(int j=tile;j<nlink;j+=tiles) {
        int l=ids[j];
        Q h=make_double4(0.,0.,0.,0.),f=h;
        for(int k=0;k<maxdeg;k++) {
            int4 z=st[l*maxdeg+k];
            if(z.w==0) break;
            const int *a=coef+3*(abs(z.w)-1);
            int slope=a[1]+a[2];
            Q v=prod(prod(getlink(q,z.x,n,c),getlink(q,z.y,n,c)),
                     getlink(q,z.z,n,c));
            Q u=z.w>0?star(v):v;
            f=madd(u,(Real)slope,f);
            h=madd(u,p[0]*(a[0]+slope*p[1]),h);
        }
        Q u=q[l*n+c];
        Real x=dot(f,u);
        score+=0.5*x;
        drift+=-3.*x+dot(f,h)-x*dot(u,h);
        gamma+=dot(f,f)-x*x;
    }
    out[index]=score;
    out[index+tiles*n]=drift;
    out[index+2*tiles*n]=gamma;
}
