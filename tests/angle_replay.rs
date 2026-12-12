// Integer interval replay of the conditional-angle estimate. No crates,
// floating point or precomputed interval certificates are required.
//
//   rustc -O -C overflow-checks=yes angle_replay.rs
//   ./angle_replay
//
// The interval grid is 2^-52. Only the two endpoints rounded away from
// the interval are used. See the gauge-cuts paper for the operator argument.
use std::ops::{Add, Sub, Mul, Div, Neg};

const B:i128=1_i128<<52;
const ONE:I=I(B,B);
const ZERO:I=I(0,0);
const ERROR:I=I(-1,1);

#[derive(Clone,Copy,Debug)]
struct I(i128,i128);
fn floor(a:i128,b:i128)->i128 {assert!(b>0); a.div_euclid(b)}
fn ceil(a:i128,b:i128)->i128 {-floor(-a,b)}
fn int(a:i128)->I {I(a*B,a*B)}
fn rat(a:i128,b:i128)->I {int(a)/b}

impl I {
    fn sq(self)->I {
        let lo=if self.0<=0 && self.1>=0 {0} else {self.0.abs().min(self.1.abs())};
        let hi=self.0.abs().max(self.1.abs());
        I(floor(lo*lo,B),ceil(hi*hi,B))
    }
    fn sqrt(self)->I {
        assert!(self.0>=0);
        let l=(self.0*B).isqrt();
        let u=(self.1*B).isqrt();
        I(l,u+i128::from(u*u<self.1*B))
    }
    fn mid(self)->I {let a=(self.0+self.1)/2; I(a,a)}
    fn exp(self)->I {
        // Taylor through degree 16 at x/8. For |x/8|<=2/5 the error is
        // at most 2*(2/5)^17/17!, smaller than one grid unit.
        let y=self/8;
        assert!(y.0>=-B*2/5 && y.1<=B*2/5);
        let mut f=ONE;
        for j in (1_i128..=16).rev() {f=ONE+(f*y)/j;}
        (f+ERROR).sq().sq().sq()
    }
    fn inside(self,lo:I,hi:I)->bool {lo.1<self.0 && self.1<hi.0}
}
impl Add for I {type Output=Self;fn add(self,r:Self)->Self{I(self.0+r.0,self.1+r.1)}}
impl Neg for I {type Output=Self;fn neg(self)->Self{I(-self.1,-self.0)}}
impl Sub for I {type Output=Self;fn sub(self,r:Self)->Self{self+(-r)}}
impl Mul for I {
    type Output=Self;
    fn mul(self,r:Self)->Self{
        let ar=[self.0*r.0,self.0*r.1,self.1*r.0,self.1*r.1];
        I(floor(*ar.iter().min().unwrap(),B),ceil(*ar.iter().max().unwrap(),B))
    }
}
impl Div<i128> for I {
    type Output=Self;
    fn div(self,n:i128)->Self{I(floor(self.0,n),ceil(self.1,n))}
}
impl Div<I> for I {
    type Output=Self;
    fn div(self,r:I)->Self{
        assert!(r.0>0);
        let lo=if self.0<0 {r.0}else{r.1};
        let hi=if self.1<0 {r.1}else{r.0};
        I(floor(self.0*B,lo),ceil(self.1*B,hi))
    }
}

fn moments(q:I)->(I,I){
    // Series in v=q/4. For |v|<=4 the tail after degree 16 is at
    // most 2*4^17/(17!*18!) for either series, below one grid unit.
    let v=q/4;
    assert!(v.0>=-4*B && v.1<=4*B);
    let (mut f,mut g)=(ONE,ONE);
    for i in (1_i128..=16).rev(){
        f=ONE+f*v/(i*(i+1));
        g=ONE+g*v/(i*(i+2));
    }
    (f+ERROR,g/4+ERROR)
}

fn node(j:i32,n:i32)->I {
    // cos(j*pi/n) by nested square roots for n a power of two.
    assert!(j>0 && j<n);
    if 2*j==n {return ZERO;}
    if 2*j>n {return -node(n-j,n);}
    ((ONE+node(j,n/2))/2).sqrt()
}

#[derive(Clone,Copy)]
struct Row {mass:I,z:I,s:I,w:I,a:I,b:I}

fn verify(k:I,p:I,c:I,nodes:&[(I,I,I)])->bool {
    let (base,y)=moments(k.sq());
    let m=k*y/base;
    if m.1>=rat(3,5).0 {return false;}
    let mut rows=Vec::with_capacity(31);
    let (mut zz,mut zs,mut ss)=(ZERO,ZERO,ZERO);
    for &(x,s,omega) in nodes{
        let z=x-m;
        let w=ONE+m.sq()-int(2)*m*x;
        let u=k+p*z;
        let (f,g)=moments(u.sq()+p.sq()*s);
        let pref=(-p*m*z).exp()/base;
        let mass=omega*(k*x).exp()/base;
        let a=pref*(g*u-m*f);
        let b=pref*p*g;
        zz=zz+mass*z.sq().sq();
        zs=zs+mass*z.sq()*s;
        ss=ss+mass*s.sq();
        rows.push(Row{mass,z,s,w,a,b});
    }
    // Positive 31-node rule on the semicircle, exact through degree 61.
    // For the complex disk bound 10^18 the quadrature error is below 2^-52.
    let h2=(rat(85,100)*p.sq()).sq()*
        ((zz+ERROR).sq()+int(2)*(zs+ERROR).sq()+(ss+ERROR).sq()/5);
    let h=rat(9,100);
    if h2.1>=h.sq().0{return false;}
    let lower=c/(ONE+rat(3,1000)*k+rat(5,1000)*k.sq());
    if lower.0<=h.1{return false;}
    let d=p.sq()*(rat(1,4)-p.sq()*rat(8,5).sq()/192)/2;
    for trans in [false,true] {
        let (mut den,mut raw,mut num)=(ZERO,ZERO,ZERO);
        for &r in &rows{
            let w=if trans {r.s} else {r.z.sq()};
            den=den+r.mass*w;
            raw=raw+r.mass*w*r.w;
            num=num+r.mass*(if trans {r.s*r.b} else {r.z*r.a});
        }
        den=den+ERROR;
        if den.0<=0{return false;}
        let avg=(raw+ERROR)/den;
        let val=(num+ERROR)/den;
        if !avg.inside(ZERO,rat(6,5)) || !val.inside(ZERO,ONE) {return false;}
        let (mut e2,mut r2)=(ZERO,ZERO);
        for &r in &rows{
            let w=if trans {r.s} else {r.z.sq()};
            let loss=if trans {r.s*(r.b-val.mid()).sq()} else {(r.a-r.z*val.mid()).sq()};
            e2=e2+r.mass*loss;
            r2=r2+r.mass*w*(r.w-avg.mid()).sq();
        }
        // Use a fixed H <= 9/100 and (s+t)^2 <= 2(s^2+t^2).
        let cross=int(2)*((e2+ERROR)+rat(45,10000).sq()*(r2+ERROR))/den;
        let slack=lower*(ONE+d*avg)-val-cross/(lower-h);
        if slack.0<=rat(1,1_000_000).1 {return false;}
    }
    true
}

fn certify(p:I,c:I,nodes:&[(I,I,I)]) {
    let mut todo:Vec<_>=(0..792).map(|j|(j*(B/256),B/256)).collect();
    let (mut count,mut cover)=(0_u64,0_i128);
    let mut min_width=B;
    assert!(6*p.1<792*(B/256) && 792*(B/256)<rat(31,10).0);
    while let Some((x,w))=todo.pop() {
        if verify(I(x,x+w),p,c,nodes) {
            cover+=w;
            count+=1;
            min_width=min_width.min(w);
        } else {
            assert!(w>B/(1<<25),"failed to bound k near {}/{}",x,B);
            todo.push((x,w/2));
            todo.push((x+w/2,w/2));
        }
    }
    assert_eq!(cover,792*(B/256));
    println!("PASS  intervals={}  max_depth={}  margin>1/1000000",
             count,52-min_width.ilog2());
}

fn main() {
    let nodes:Vec<_>=(1..32).map(|j|{
        let x=node(j,32);
        let s=ONE-x.sq();
        (x,s,s/16)
    }).collect();
    let maxp=rat(64,125);
    let maxc=rat(507,4000);
    let limit=rat(31,10);
    let span=rat(8,5);
    let b=maxp*span.sq();
    assert!((b.exp()-ONE-b).1 < (rat(85,100)*b.sq()).0);
    assert!((maxp.sq()*span.sq()/8).1<ONE.0);
    assert!((rat(6,5)*maxp.sq()*maxp*span/96).1<rat(3,1000).0);
    assert!((rat(6,5)*maxp.sq()/64).1<rat(5,1000).0);
    assert!((maxc*(ONE+rat(3,1000)*limit+rat(5,1000)*limit.sq())*maxp.sq()/8).1<rat(45,10000).0);
    certify(maxp,maxc,&nodes);
    certify(rat(1,2),rat(31,250),&nodes);
}
