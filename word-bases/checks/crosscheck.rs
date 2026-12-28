//! A second enumeration of the four-word residue classes.
//!
//! No dependency other than the Rust standard library. The first stage
//! uses all 156 words directly modulo 24. Later stages use the expanded
//! formula for a word with up to three ones and no row permutation.
use std::collections::HashMap;

type Word = [usize; 3];
type Point = [i64; 3];
type Family = ([Word; 4], i64);
const NONE: usize = usize::MAX;

fn words(n: usize) -> Vec<Word> {
    let mut w = vec![[NONE; 3]];
    for a in 0..n {
        w.push([a, NONE, NONE]);
        for b in 0..n {
            w.push([a, b, NONE]);
            for c in 0..n {
                w.push([a, b, c]);
            }
        }
    }
    w
}
fn powers(n: usize, m: i64, base: i64) -> Vec<i64> {
    let mut v = vec![1_i64];
    for j in 0..n {
        v.push(v[j] * base % m);
    }
    v
}
struct Table {
    m: i64,
    two: Vec<i64>,
    three: Vec<i64>,
}
impl Table {
    fn new(cut: usize, period: usize, m: i64) -> Self {
        // 6 m^3 + 2 < 2^63. In the closed formulas every pairwise
        // product is reduced before multiplication by the next power.
        assert!((3..=1_100_000).contains(&m));
        let n = cut + period;
        let two = powers(n, m, 2);
        let three = powers(n, m, 3);
        assert_eq!((two[cut],three[cut]),(two[n],three[n]));
        Table { m, two, three }
    }
    fn row(&self, [a,b,c]: Word) -> Point {
        let m = self.m;
        if a == NONE {return [0,0,0];}
        let t = self.two[a];
        if b == NONE {return [t,0,0];}
        let x = (2*t+1)*self.two[b] % m;
        let y = t*self.three[b] % m;
        if c == NONE {return [x,y,0];}
        [(2*x+1)*self.two[c]%m, (3*y+x)*self.three[c]%m,
          y*self.two[c]%m*self.two[c]%m]
    }
}

#[inline(always)]
fn volume([[a,b,c],[d,e,f],[g,h,i],[j,k,l]]: [Point;4]) -> i64 {
    let (u,v,w) = (d-a,e-b,f-c);
    let (x,y,z) = (g-a,h-b,i-c);
    let (r,s,t) = (j-a,k-b,l-c);
    u*(y*t-z*s)-v*(x*t-z*r)+w*(x*s-y*r)
}

fn first() -> Vec<Family> {
    let t = Table::new(3,2,24);
    let mut w = words(5);
    assert_eq!(w.len(),156);
    // The sort only fixes orientation for comparison of the final files.
    w.sort_by_key(|a| (0..3).fold(0, |z,i| z + ((match a[i] {
        NONE => 0, 0 => 1, _ => 2,
    }) << i)));
    let p:Vec<_> = w.iter().map(|v| t.row(*v)).collect();
    let mut result=Vec::new();
    for i in 0..w.len() {
      for j in 0..i {
       for k in 0..j {
        for l in 0..k {
          let a = [l,k,j,i];
          let s=match volume(a.map(|r| p[r])).rem_euclid(24) {
              1 => 1, 23=> -1, _ => continue,
          };
          result.push((a.map(|r| w[r]),s));
        }
       }
      }
    }
    result
}

// Inverse image of a representative using the canonical reduction formula.
fn lift(r: usize, h: usize, l: usize, n: usize) -> Vec<usize> {
    if r == NONE || r < h {return vec![r];}
    let mut v=Vec::new();
    for a in (r..n).step_by(l) {v.push(a);}
    v
}

fn extend<const M:i64>(old: &[Family], h:usize, l:usize, cut:usize, period:usize,
                  extra:&[i64]) -> Vec<Family> {
    assert!(h<=cut && period%l==0);
    let first=Table::new(cut,period,M);
    let rest:Vec<_>=extra.iter().map(|m|Table::new(cut,period,*m)).collect();
    let mut cache=HashMap::new();
    for &(family,_) in old {
      for word in family {
        cache.entry(word).or_insert_with(||{
            let [a,b,c] = word.map(|r|lift(r,h,l,cut+period));
            let mut v=Vec::new();
            for &x in &a {for &y in &b {for &z in &c {
                let w=[x,y,z];
                v.push((w,first.row(w)));
            }}}
            v
        });
      }
    }
    let mut next=Vec::new();
    for &(family,s) in old {
        let [a,b,c,d]=family.map(|w|&cache[&w]);
        for &(u,x) in a {for &(v,y) in b {for &(r,z) in c {for &(f,t) in d {
            if (volume([x,y,z,t])-s)%M!=0 {continue;}
            let w=[u,v,r,f];
            if rest.iter().all(|m| (volume(w.map(|e|m.row(e)))-s)%m.m==0) {
                next.push((w,s));
            }
        }}}}
    }
    eprintln!("period {}: {}",period,next.len());
    next
}
fn main() {
    let v = first();
    assert_eq!(v.len(),27854);
    eprintln!("period 2: {}", v.len());
    let v=extend::<240>(&v,3,2,4,4,&[]);
    let v=extend::<65520>(&v,4,4,4,12,&[]);
    let v=extend::<51319>(&v,4,12,4,36,&[27]);
    let v=extend::<951473>(&v,4,36,6,144,&[64]);
    let v=extend::<193>(&v,6,144,7,288,&[128]);
    let v=extend::<852841>(&v,7,288,7,1440,&[25,181,241]);
    let v=extend::<47197>(&v,7,1440,7,4320,&[81,271,541,2161,8641,15121]);
    let v=extend::<1153>(&v,7,4320,8,8640,&[3457,256]);
    let v=extend::<331777>(&v,8,8640,8,25920,&[243,163,811,1297,1621,2593,3889,6481,10369]);
    let v=extend::<641>(&v,8,25920,9,51840,&[512,769]);
    assert_eq!(v.len(),209);
    for (family,s) in v {
        print!("{}",s);
        for w in family {
            let n=w.iter().filter(|a|**a!=NONE).count();
            print!(" {}",n);
            for x in &w[..n] {print!(",{}",x);}
        }
        println!();
    }
}
