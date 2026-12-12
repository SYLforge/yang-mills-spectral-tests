//! Outward interval checks for one-link moments and a two-link norm bound.
//! Input is the fresh output of su3_tables.py. No other crates.
//! Normal IEEE binary64, round-to-nearest. No relaxed floating-point flags.
use std::ops::{Add,Sub,Mul,Div,Neg};
use std::path::Path;
use std::sync::atomic::{AtomicUsize,Ordering};
use std::thread;
type F=f64;

#[derive(Debug,Default,Clone,Copy)]
struct B {lo:F,hi:F}
const O:B=B{lo:0.,hi:0.};
const ONE:B=B{lo:1.,hi:1.};
fn num(x:F)->B {B{lo:x,hi:x}}
fn rat(a:i32,b:i32)->B { num(a as F)/num(b as F) }
impl B {
    fn sq(self)->Self {
        let u=self.lo*self.lo;
        let v=self.hi*self.hi;
        Self{lo:if self.lo<=0. && self.hi>=0.{0.}else{u.min(v).next_down().max(0.)},
             hi:u.max(v).next_up()}
    }
    fn inverse(self)->Self {
        assert!(self.lo>0.);
        B{lo:(1./self.hi).next_down(),hi:(1./self.lo).next_up()}
    }
    fn root(self)->Self {
        assert!(self.lo>=0.);
        B{lo:self.lo.sqrt().next_down().max(0.),hi:self.hi.sqrt().next_up()}
    }
    fn exp(self)->Self {
        assert!(self.lo>=0. && self.hi<2.);
        let (mut a,mut t)=(ONE,ONE);
        for i in 1..=22 {t=t*self/num(i as F);a=a+t;}
        B{lo:a.lo,hi:(a+t*self*num(2.)/num(23.)).hi}
    }
    fn contains(self,x:F)->bool {self.lo<=x && x<=self.hi}
}
impl Add for B {
    type Output=B;
    #[inline] fn add(self,b:B)->B {B{lo:(self.lo+b.lo).next_down(),hi:(self.hi+b.hi).next_up()}}
}
impl Sub for B {
    type Output=B;
    #[inline] fn sub(self,b:B)->B {B{lo:(self.lo-b.hi).next_down(),hi:(self.hi-b.lo).next_up()}}
}
impl Neg for B {
    type Output=B;
    #[inline] fn neg(self)->B {B{lo:-self.hi,hi:-self.lo}}
}
impl Mul for B {
    type Output=B;
    #[inline] fn mul(self,b:B)->B {
        let u=self.lo*b.lo;let v=self.lo*b.hi;let w=self.hi*b.lo;let x=self.hi*b.hi;
        B{lo:u.min(v).min(w.min(x)).next_down(),hi:u.max(v).max(w.max(x)).next_up()}
    }
}
impl Div for B {
    type Output=B;
    #[inline] fn div(self,b:B)->B {self*b.inverse()}
}

#[derive(Default,Debug,Clone,Copy)]
struct Z {x:B,y:B}
const ZERO:Z=Z{x:O,y:O};
const UNIT:Z=Z{x:ONE,y:O};
impl Z {
    fn real(x:B)->Self{Z{x,y:O}}
    fn conj(self)->Self {Z{x:self.x,y:-self.y}}
    fn sq(self)->B {let q=self.x.sq()+self.y.sq();B{lo:q.lo.max(0.),hi:q.hi}}
    fn scale(self,a:B)->Self{Z{x:self.x*a,y:self.y*a}}
}
impl Add for Z {
    type Output=Z;
    fn add(self,b:Z)->Z {Z{x:self.x+b.x,y:self.y+b.y}}
}
impl Sub for Z {
    type Output=Z;
    fn sub(self,b:Z)->Z {Z{x:self.x-b.x,y:self.y-b.y}}
}
impl Mul for Z {
    type Output=Z;
    fn mul(self,b:Z)->Z {Z{x:self.x*b.x-self.y*b.y,y:self.x*b.y+self.y*b.x}}
}

type Field=[Z;3];
type Mat=[[B;7];7];
const EMPTY:Mat=[[O;7];7];
struct Moments {
    f:B,
    mean:Field,  // unnormalized coordinates of the probability mean E_H U_ii
    block:[Mat;4], // Gram without division by f. Off-diagonal blocks use 1..=4.
}
#[derive(Clone,Copy)]
struct Params {beta:B,c0:B,sixc1:B,omega:B,d0:B,d1:B}
struct Term{d:[i32;3],k:usize,coef:Vec<B>}
struct Group{rad:i32,err:B,fields:Vec<Vec<Term>>}
struct Table{p:Params,g:Vec<Group>}
struct Input<'a>(&'a [u8]);
impl Input<'_>{
    fn i(&mut self)->i32 {
        let z=i32::from_le_bytes(self.0[..4].try_into().unwrap());
        self.0=&self.0[4..];z
    }
    fn f(&mut self)->F {
        let z=F::from_le_bytes(self.0[..8].try_into().unwrap());
        self.0=&self.0[8..];z
    }
    fn ball(&mut self)->B {
        let b=B{lo:self.f(),hi:self.f()};
        assert!(b.lo>0. && b.hi.is_finite() && b.lo<=b.hi);b
    }
    fn upper(&mut self)->B {num(self.ball().hi)}
}
fn read(path:&Path)->Table {
    let bytes=std::fs::read(path).unwrap();
    assert_eq!(&bytes[..8],b"SU3grid1");
    let mut s=Input(&bytes[8..]);
    let p=Params{beta:s.ball(),c0:s.upper(),sixc1:s.upper(),omega:s.upper(),
                 d0:s.upper(),d1:s.upper()};
    // At this scale the endpoints are consecutive binary64 numbers.
    // Their exact binary values bracket the rational 6/5.
    assert_eq!(p.beta.lo,1.2_f64);
    assert_eq!(p.beta.hi,1.2_f64.next_up());
    let mut g=vec![];
    for r in (2..=16).step_by(2) {
        assert_eq!(s.i(),12+3*r);
        let t=s.ball();
        let mut fields=vec![];
        for _ in 0..16 {
            let mut elems=vec![];
            loop {
                let d=[s.i(),s.i(),s.i()];
                let k=s.i();
                if k<0{break}
                assert_eq!(k,(12+3*r-d.iter().map(|x|x.abs()).sum::<i32>())/2);
                let k=k as usize;
                let len=(k+1)*(k+2)*(k+3)/6;
                elems.push(Term{d,k,coef:(0..len).map(|_|s.ball()).collect()});
            }
            fields.push(elems);
        }
        g.push(Group{rad:r,err:B{lo:-t.hi,hi:t.hi},fields});
    }
    assert!(s.0.is_empty());
    Table{p,g}
}

// Each Horner multiplication and addition has nonnegative inputs.
// mul_add is a single correctly rounded operation.
#[inline(always)]
fn horner(x:B,y:B,c:B)->B {
    B{lo:x.lo.mul_add(y.lo,c.lo).next_down().max(0.),
      hi:x.hi.mul_add(y.hi,c.hi).next_up()}
}
fn evaluate(t:&Term,r:&[B;3])->B {
    let mut p=O;
    let mut seq=t.coef.iter();
    for i in 0..=t.k {
        let mut q=O;
        for j in 0..=i {
            let mut z=O;
            for _ in 0..=j {
                z=horner(z,r[2],*seq.next().unwrap());
            }
            q=horner(q,r[1],z);
        }
        p=horner(p,r[0],q);
    }
    p
}

fn moment(h:Field,table:&Table)->Moments {
    let bound=h.iter().fold(O,|s,x|s+x.sq().root())/num(3.);
    let g=table.g.iter().find(|t|bound.hi<=t.rad as F).expect("field range");
    let z=h.map(|w|w.scale(rat(1,6)));
    let r=z.map(|w|w.sq());
    let mut power=[[UNIT;32];3];
    for u in 0..3 {
        for v in 1..32 {power[u][v]=power[u][v-1]*z[u];}
    }
    let mut out=[ZERO;16];
    for (i,list) in g.fields.iter().enumerate() {
        let mut sum=ZERO;
        for t in list {
            let mut factor=UNIT;
            for a in 0..3 {
                let l=t.d[a];
                let q=power[a][l.unsigned_abs() as usize];
                factor=factor*if l>0{q.conj()}else{q};
            }
            sum=sum+factor.scale(evaluate(t,&r));
        }
        out[i]=sum+Z{x:g.err,y:g.err};
    }
    let f=out[0].x;
    assert!(out[0].y.contains(0.) && f.lo>0.);
    let u=[out[1],out[2],out[3]];
    let mean=u.map(|x|x.scale(f.inverse()));
    let mut p=[[ZERO;3];3];
    let mut q=p;
    let mut l=4;
    for i in 0..3 {
        for j in i..3 {
            p[i][j]=out[l];p[j][i]=p[i][j];
            q[i][j]=out[l+6];q[j][i]=q[i][j].conj();
            if i==j {assert!(q[i][i].y.contains(0.));q[i][i].y=O;}
            l+=1;
        }
    }
    let mut block=[EMPTY;4];
    let a=&mut block[0];
    a[0][0]=f;
    for i in 0..3 {
        a[0][i+1]=u[i].x;a[i+1][0]=u[i].x;
        a[0][i+4]=u[i].y;a[i+4][0]=u[i].y;
        for j in 0..3 {
            a[i+1][j+1]=(q[i][j].x+p[i][j].x)*num(0.5);
            a[i+4][j+4]=(q[i][j].x-p[i][j].x)*num(0.5);
            a[i+1][j+4]=(p[i][j].y-q[i][j].y)*num(0.5);
            a[i+4][j+1]=(p[i][j].y+q[i][j].y)*num(0.5);
        }
    }
    for (l,(i,j,k)) in [(0,1,2),(0,2,1),(1,2,0)].into_iter().enumerate() {
        let m=&mut block[l+1];
        let u2=(f-q[i][i].x-q[j][j].x+q[k][k].x)*num(0.25);
        let v=(p[i][j]-u[k].conj()).scale(num(0.5));
        for i in 1..5 {m[i][i]=u2;}
        m[1][2]=v.x;m[2][1]=v.x;m[3][4]=-v.x;m[4][3]=-v.x;
        for (i,j) in [(1,4),(2,3)]{m[i][j]=v.y;m[j][i]=v.y;}
    }
    Moments{f,mean,block}
}

// A strictly positive lower endpoint at every symmetric elimination pivot
// suffices for positive definiteness of the exact matrix.
fn pivots(mut a:Mat,first:usize,end:usize)->Option<F> {
    let mut smallest=F::INFINITY;
    for i in first..end {
        if !(a[i][i].lo>0. && a[i][i].hi.is_finite()){return None}
        smallest=smallest.min(a[i][i].lo);
        let inv=a[i][i].inverse();
        for j in i+1..end {
            let q=a[j][i]*inv;
            for k in j..end {a[k][j]=a[k][j]-q*a[k][i];}
        }
    }
    Some(smallest)
}

fn covariance(v:&Moments)->bool {
    let f=v.f;
    let inv=f.inverse();
    for (j,m) in v.block.iter().enumerate() {
        let mut a=EMPTY;
        let end=if j==0{7}else{5};
        for i in 1..end {
            for l in 1..=i {
                a[i][l]=m[i][0]*m[l][0]*inv-m[i][l];
                if i==l{a[i][l]=a[i][l]+rat(369,1000)*f;}
            }
        }
        if pivots(a,1,end).is_none(){return false}
    }
    true
}

fn shifted(t:Field,a:Field,b:B)->Field {
    std::array::from_fn(|i| t[i]-a[i].scale(b))
}
fn add(t:Field,s:Field)->Field {std::array::from_fn(|i|t[i]+s[i])}

fn certificate(t:Field,a:Field,c:B,table:&Table)->Result<(F,F),usize> {
    let p=table.p;
    let v=shifted(t,a,p.beta);
    let w=shifted(v,a,p.beta);
    let f=moment(t,table).f;
    let gv=moment(v,table);
    let gw=moment(w,table);
    let gww=moment(add(w,w),table);
    let gwv=moment(add(w,v),table);
    let gvv=moment(add(v,v),table);
    let mut exponent=p.beta*a.iter().fold(O,|s,y|s+y.sq())/num(3.);
    exponent.lo=exponent.lo.max(0.);
    let e=exponent.exp();
    let h=e*((p.d0-p.d1)*gw.f.sq()+p.d1*gww.f).root()/f;
    if h.hi>=c.lo{return Err(4)}
    let cost=e*p.omega/((c-h)*f.sq());
    let c0=c/p.c0;
    let c1=c/p.sixc1;
    let mut low=F::INFINITY;
    for l in 0..4 {
        let (i0,end)=if l==0{(0,7)}else{(1,5)};
        let mut g=EMPTY;
        let mut residual=EMPTY;
        let mut cmean=[O;7];
        let mut m=EMPTY;
        let mut test=EMPTY;
        for i in i0..end {
            cmean[i]=gv.block[l][i][0]/(f*(ONE+c));
            for j in i0..end {
                m[i][j]=gw.block[l][i][j]-cmean[i]*gv.block[l][0][j];
            }
        }
        for i in i0..end {
            for j in i0..=i {
                g[i][j]=gw.block[l][i][j]/f-(ONE+c)*cmean[i]*cmean[j];
                let mut y=gww.block[l][i][j]
                    -gwv.block[l][i][0]*cmean[j]-gwv.block[l][0][j]*cmean[i]
                    +gvv.f*cmean[i]*cmean[j];
                for k in i0..end {
                    y=y-m[i][k]*m[j][k]*if k==0{ONE}else{num(6.)};
                }
                residual[i][j]=y;
                let diag=if i!=j {O}else if i==0{c0}else{c1};
                test[i][j]=diag-e*(g[i][j]+cost*residual[i][j]);
            }
        }
        if let Some(x)=pivots(test,i0,end){low=low.min(x)}else{return Err(l)}
    }
    Ok((low,h.hi))
}

#[derive(Clone,Copy,Debug)]
struct Cell {a:[i32;4],w:i32}
const DEN:i32=64;
impl Cell {
    fn at(&self,bits:i32)->Field {
        let [a,b,c,d]:[B;4]=std::array::from_fn(|i|{
            let r=if bits<0{self.w as F*0.5}else{((bits>>i)&1) as F*self.w as F};
            num((self.a[i] as F+r)/(DEN as F))
        });
        [Z::real(a),Z::real(b),Z{x:c,y:d}]
    }
    fn child(&self,bits:i32)->Self {
        let w=self.w/2;
        Self{a:std::array::from_fn(|i|self.a[i]+w*((bits>>i)&1)),w}
    }
    fn possible(&self,main:bool)->bool {
        let [a,b,c,d]=self.a;
        let w=self.w;
        let min_c=c.max(-c-w).max(0);
        if b>a || min_c*min_c+d*d>(b+w)*(b+w){return false}
        if main && (4*a>=27*DEN || a+b-c-w>11*DEN){return false}
        true
    }
}
#[derive(Debug)]
struct Stats {
    count:[usize;6],
    tested:usize,
    cov:usize,
    low:F,
    high:F,
    failures:usize
}
impl Stats {
    fn new()->Self{Self{count:[0;6],tested:0,cov:0,low:1.,high:0.,failures:0}}
    fn merge(&mut self,s:Self){
        self.tested+=s.tested;
        self.cov+=s.cov;
        self.low=self.low.min(s.low);
        self.high=self.high.max(s.high);
        self.failures+=s.failures;
        for j in 0..6{self.count[j]+=s.count[j];}
    }
}
fn check(cell:Cell,table:&Table,k:usize,s:&mut Stats,depth:usize) {
    if !cell.possible(true){return}
    let a=moment(cell.at(-1),table).mean;
    assert!(a.iter().all(|x|x.sq().hi<=rat(13,25).sq().lo),"center {:?}",cell);
    let c=rat(31,250);
    let mut low:F=1.;
    let mut high:F=0.;
    for b in 0..16 {
        s.tested+=1;
        match certificate(cell.at(b),a,c,table) {
            Ok((u,h))=>{low=low.min(u);high=high.max(h)},
            Err(j)=>{
                if k>=depth {
                    if s.failures<3{eprintln!("Unresolved {:?} vertex {} block {}",cell,b,j);}
                    s.failures+=1;
                } else {
                    for t in 0..16{ check(cell.child(t),table,k+1,s,depth); }
                }
                return
            }
        }
    }
    s.count[k]+=1;
    s.low=s.low.min(low);
    s.high=s.high.max(high);
}

fn main() {
    let args:Vec<_>=std::env::args().collect();
    assert!((2..=5).contains(&args.len()),"input.coeff [threads] [depth] [sample stride]");
    let table=read(Path::new(&args[1]));
    let jobs=args.get(2).map(|x|x.parse::<usize>().unwrap()).unwrap_or(4);
    let depth=args.get(3).map(|x|x.parse::<usize>().unwrap()).unwrap_or(4);
    let stride=args.get(4).map(|x|x.parse::<usize>().unwrap()).unwrap_or(1);
    assert!(jobs>=1 && depth<=5 && stride>0);
    let mut cells=vec![];
    let mut vertices=std::collections::BTreeSet::new();
    let mut total=0;
    for a in 0..14 {
        for b in 0..=a {
            for c in -b-1..=b {
                for d in 0..=b {
                    let cell=Cell{a:[a,b,c,d].map(|x|x*32),w:32};
                    if cell.possible(false) {
                        for mask in 0..16 {
                            let v:[i32;4]=std::array::from_fn(|i|cell.a[i]+32*((mask>>i)&1));
                            vertices.insert(v);
                        }
                    }
                    if cell.possible(true) {
                        if total%stride==0{cells.push(cell);}
                        total+=1;
                    }
                }
            }
        }
    }
    eprintln!("beta [{:.15}, {:.15}] covariance {} base {} chosen {}",
              table.p.beta.lo,table.p.beta.hi,vertices.len(),total,cells.len());
    assert_eq!((vertices.len(),total),(13756,5578));
    let vert:Vec<_>=vertices.into_iter().collect();
    let idx=AtomicUsize::new(0);
    let mut all=Stats::new();
    thread::scope(|sc|{
        let mut workers=vec![];
        for _ in 0..jobs {
            workers.push(sc.spawn(||{
                let mut s=Stats::new();
                loop {
                    let n=idx.fetch_add(1,Ordering::Relaxed);
                    if n<vert.len(){
                        let v=Cell{a:vert[n],w:0};
                        let u=moment(v.at(0),&table);
                        assert!(covariance(&u),"covariance {:?}",v);
                        s.cov+=1;
                    }else if n<vert.len()+cells.len(){
                        let c=n-vert.len();
                        if c%500==0 {eprintln!("box {} / {}",c,cells.len());}
                        check(cells[c],&table,0,&mut s,depth);
                    }else{break}
                }
                s
            }));
        }
        for e in workers{all.merge(e.join().unwrap());}
    });
    assert_eq!(all.cov,vert.len());
    if all.failures!=0 {panic!("unresolved {:?}",all);}
    assert!(all.low>0. && all.high<0.124 && all.tested>=16*all.count.iter().sum::<usize>());
    let verdict=if stride==1{"PASS"}else{"SAMPLE"};
    println!("{} {:?}",verdict,all);
}
