// Rust 2021. Independent split by CUT, using summation by parts:
//   score = sum_i y_i * (z[t_i] - z[t_{i+1}]), z[t_{h+1}]=0.
// Store a left path without its last endpoint, and a right path with
// every endpoint including the terminal one. Neither side uses gap lengths.
// Compile with -O -C overflow-checks=yes. Optional last width, default 32.

type Term = (i64, usize);

fn extend(from: &[Term], dest: &mut Vec<Term>, difference: i64, a: usize, c: usize) {
    for &(v, h) in from {
        for y in (a+1)..=c {
            dest.push((v + (y as i64)*difference, h+1));
        }
    }
}

fn join(u: &[Term], v: &[Term], delta: i64, counts: &mut [[u64;2]]) {
    let (short,long) = if u.len()<=v.len() { (u,v) } else { (v,u) };
    for &(x,h) in short {
        for (column, target) in [-1,1].iter().enumerate() {
            let goal = target-delta-x;
            let lo = long.partition_point(|&(y,_)| y<goal);
            for &(y,k) in &long[lo..] {
                if y!=goal { break; }
                counts[h+k][column] += 1;
            }
        }
    }
}

fn count(n: usize) {
    let mut z = vec![0i64; n+2];
    z[0]=1;
    for i in 1..=n {
        for j in (1..=i).rev() {
            z[j] -= z[j-1];
        }
    }
    let b=n/2;
    // An empty left path is dealt with separately.
    let mut left: Vec<Vec<Term>> = vec![Vec::new(); b+1];
    for t in 1..=b {
        let mut v = vec![(0,1)];
        for a in 1..t {
            extend(&left[a], &mut v, z[a]-z[t], a, t);
        }
        v.sort_unstable();
        left[t]=v;
    }
    // Index n+1 represents the empty right path and the last possible endpoint.
    let mut right: Vec<Vec<Term>> = vec![Vec::new();n+2];
    right[n+1].push((0,0));
    let mut totals = vec![[0u64;2]; n+1];
    for c in (b+1..=n+1).rev() {
        if c<=n {
            let mut v=Vec::new();
            for d in (c+1)..=n+1 {
                extend(&right[d], &mut v, z[c]-z[d], c, d);
            }
            for &(s,h) in &v {
                if s==1 || s== -1 {
                    totals[h][(s==1) as usize]+=1;
                }
            }
            v.sort_unstable();
            right[c]=v;
        }
        for a in 1..=b {
            for y in (a+1)..=c {
                join(&left[a], &right[c], (y as i64)*(z[a]-z[c]), &mut totals);
            }
        }
    }
    for (h,[minus,plus]) in totals.into_iter().enumerate().skip(1) {
        println!("{n},{h},{},{minus},{plus},{}", n-h, minus+plus);
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    assert!(args.len()<=1, "Expected one optional width");
    let n: usize = args.first().map_or(32, |s| s.parse().expect("Expected a width"));
    assert!((1..=32).contains(&n));
    println!("N,H,q,minus,plus,added");
    for width in 1..=n { count(width); }
}
