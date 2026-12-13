//! Integer contractions for the SU(2) spatial trace, called by tube_trace.py.
//! Normalized fixed-point values in the output still need the supplied scale.
//! Compile with rustc --edition=2021 -C overflow-checks=yes -O.
use std::io::{self,Read};
type Point=[usize;3];

fn flat([x,y,z]:Point, n:usize)->usize { (x*n+y)*n+z }
fn shift(x:Point)->Point { [x[0]+1,x[1],x[2]] }
fn folded(u:usize,n:usize)->usize { u.min(n-u) }

struct BoxGreen { n:usize, tab:Vec<i64> }
impl BoxGreen {
    fn eval(&self,x:Point,y:Point)->i64 {
        let a=[x[0].abs_diff(y[0]),x[1].abs_diff(y[1]),x[2].abs_diff(y[2])];
        let b=[folded(x[0]+y[0],self.n),folded(x[1]+y[1],self.n),folded(x[2]+y[2],self.n)];
        let mut res=0;
        for i in 0..8 {
            let v=[if i&1==0 {a[0]}else{b[0]},if i&2==0 {a[1]}else{b[1]},
                   if i&4==0 {a[2]}else{b[2]}];
            let p=self.tab[flat(v,self.n/2+1)];
            res+=if [0,3,5,6].contains(&i) {p}else{-p};
        }
        assert!(res>=0);
        (res+(1i64<<18))>>19
    }
}
fn main() {
    let mut input=String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut it=input.split_whitespace();
    let r:usize=it.next().unwrap().parse().unwrap();
    assert!(r<=17);
    let l=2*r+2;
    let g=BoxGreen{n:2*l,tab:it.map(|s|s.parse().unwrap()).collect()};
    assert_eq!(g.tab.len(),(l+1).pow(3));
    let mut p=vec![0i128;l.pow(3)];
    let c=[r+1;3];
    let mut points=vec![];
    for i in 1..l {
        for j in 1..l {
            for k in 1..l {
                let x=[i,j,k];
                p[flat(x,l)]=g.eval(x,c) as i128;
                if i+1<l {points.push(x);}
            }
        }
    }
    let mut weights=vec![0i128;l.pow(3)];
    let mut count=0usize;
    for &x in &points {
        let [i,j,k]=x;
        // Midpoints of horizontal edges. Reflect each axis and swap transverse axes.
        if i>r || j>r+1 || k>j {continue;}
        let mul=2*(if j==r+1 {1}else{2})*(if k==r+1 {1}else{2})*(if k==j {1}else{2});
        count+=mul;
        let u=shift(x);
        let a=p[flat(x,l)];
        let b=p[flat(u,l)];
        for &y in &points {
            let v=shift(y);
            let h=p[flat(y,l)];
            let d=p[flat(v,l)];
            let part=b*d*(g.eval(x,y) as i128)+a*h*(g.eval(u,v) as i128)
                    -b*h*(g.eval(x,v) as i128)-a*d*(g.eval(u,y) as i128);
            let mut z=[i.abs_diff(y[0]),j.abs_diff(y[1]),k.abs_diff(y[2])];
            z.sort_unstable();
            weights[flat(z,l)]+=part*(mul as i128);
        }
    }
    assert_eq!(count,points.len());
    for i in 0..l {
        for j in i..l {
            for k in j..l {
                let v=weights[flat([i,j,k],l)];
                if v!=0 { println!("{} {} {} {}",i,j,k,v); }
            }
        }
    }
}
