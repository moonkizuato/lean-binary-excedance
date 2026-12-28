// Exhaustive congruence test in the ordinary coefficients of R.
// Standard library only. No saved candidates or block-coordinate tables.
#![forbid(unsafe_code)]
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
#[cfg(h6)]
const H: usize = 6;
#[cfg(not(h6))]
const H: usize = 7;

type V = [u32; 3];
type Gap = [u16; H];
type Triple = [Gap; 3];
type Mat = [V; 3];
const ID: Mat = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
// period, cutoff, modulus factors. The second test is done on demand.
const TABLE: [(usize, usize, u32, u32); 11] = [
    (1, 1, 2, 1),
    (2, 1, 6, 1),
    (4, 1, 30, 1),
    (4, 4, 48, 1),
    (12, 4, 819, 1),
    (60, 4, 20801, 25),
    (180, 4, 18981, 181),
    (360, 4, 2993, 1),
    (720, 4, 4097, 1),
    (2160, 4, 29539, 234253),
    (2160, 5, 2592, 1),
];
fn zero(k: u32) -> Mat {
    let pair = k * (k - 1) / 2;
    [
        [k + 1, 0, 0],
        [k * (k + 1) / 2, k, 0],
        [pair * (k + 1) / 3, pair, k - 1],
    ]
}
fn vector(m: &Mat, v: V, q: u32) -> V {
    std::array::from_fn(|i| {
        let r = m[i];
        ((r[0] as u64 * v[0] as u64 + r[1] as u64 * v[1] as u64 + r[2] as u64 * v[2] as u64)
            % q as u64) as u32
    })
}
fn times(a: &Mat, b: &Mat, q: u32) -> Mat {
    let columns: [V; 3] = std::array::from_fn(|j| vector(a, [b[0][j], b[1][j], b[2][j]], q));
    std::array::from_fn(|i| std::array::from_fn(|j| columns[j][i]))
}
fn powers(p: usize, c: usize, q: u32) -> [Vec<Mat>; H] {
    if q == 1 {
        return std::array::from_fn(|_| Vec::new());
    }
    std::array::from_fn(|i| {
        let mut v = vec![ID];
        let z = zero(i as u32 + 1);
        for j in 0..p + c {
            v.push(times(&z, &v[j], q));
        }
        assert_eq!(v[c], v[p + c], "insufficient matrix period");
        v
    })
}
fn gcd(a: u32, b: u32) -> u32 {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}
fn initial(low: bool) -> V {
    if low {
        [0, 1, 0]
    } else {
        [1, 0, 0]
    }
}
fn primitive(g: &Gap, low: bool) -> bool {
    // A divisor of the first nontrivial row persists through all later zeros.
    if let Some(i) = g.iter().position(|&x| x != 0) {
        let z = zero(i as u32 + 1);
        let v: V = std::array::from_fn(|j| z[j][low as usize]);
        return gcd(gcd(v[0], v[1]), v[2]) == 1;
    }
    true
}
struct Stage {
    p: usize,
    c: usize,
    old_p: usize,
    old_c: usize,
    mod1: u32,
    mod2: u32,
    main: [Vec<Mat>; H],
    extra: [Vec<Mat>; H],
}
impl Stage {
    fn new(i: usize) -> Self {
        let (p, c, a, b) = TABLE[i];
        let (old_p, old_c) = if i == 0 {
            (1, 0)
        } else {
            (TABLE[i - 1].0, TABLE[i - 1].1)
        };
        assert!(p % old_p == 0 && c >= old_c && p + c <= u16::MAX as usize);
        assert!(a > 1 && b >= 1 && a <= 30000 && b < 1_000_000);
        Self {
            p,
            c,
            old_p,
            old_c,
            mod1: a,
            mod2: b,
            main: powers(p, c, a),
            extra: powers(p, c, b),
        }
    }
    fn extra_pass(&self, g: &Triple, mix: bool) -> bool {
        if self.mod2 == 1 {
            return true;
        }
        let m = self.mod2;
        let v: [V; 3] = std::array::from_fn(|i| {
            let mut a = initial(mix && i == 0);
            for (k, &e) in g[i].iter().enumerate() {
                if e > 0 {
                    a = vector(&self.extra[k][e as usize], a, m)
                }
            }
            a
        });
        let mut d = 0i64;
        for j in 0..3 {
            let u = (j + 1) % 3;
            let w = (j + 2) % 3;
            d += v[2][j] as i64
                * (v[0][u] as i64 * v[1][w] as i64 - v[1][u] as i64 * v[0][w] as i64);
        }
        (d - if mix { 1 } else { -1 }) % m as i64 == 0
    }
}
#[derive(Default)]
struct Family {
    g: Vec<Gap>,
    v: Vec<V>,
}
impl Family {
    fn expand(&mut self, s: &Stage, g: &mut Gap, i: usize, v: V, low: bool) {
        if i == H {
            if s.old_c == 0 && !primitive(g, low) {
                return;
            }
            self.g.push(*g);
            self.v.push(v);
            return;
        }
        let x = g[i];
        let limit = if (x as usize) < s.old_c {
            x as usize + 1
        } else {
            s.p + s.c
        };
        for a in (x as usize..limit).step_by(s.old_p) {
            g[i] = a as u16;
            self.expand(
                s,
                g,
                i + 1,
                if a == 0 {
                    v
                } else {
                    vector(&s.main[i][a], v, s.mod1)
                },
                low,
            );
        }
        g[i] = x;
    }
    fn fill(&mut self, s: &Stage, mut start: Gap, low: bool) {
        self.g.clear();
        self.v.clear();
        self.expand(s, &mut start, low as usize, initial(low), low);
    }
}
#[derive(Default)]
struct Tally {
    n: u64,
    sum: u64,
    visits: u64,
    rows: Vec<Triple>,
}
fn fingerprint(t: &Triple) -> u64 {
    t.iter().flatten().fold(1u64, |s, &x| {
        s.wrapping_mul(4099).wrapping_add(x as u64 + 1)
    })
}
impl Tally {
    fn record(&mut self, t: &Triple, save: bool) {
        self.n += 1;
        self.sum = self.sum.wrapping_add(fingerprint(t));
        if save {
            self.rows.push(*t)
        }
    }
    fn add(&mut self, other: Self) {
        self.n += other.n;
        self.sum = self.sum.wrapping_add(other.sum);
        self.visits += other.visits;
        self.rows.extend(other.rows);
    }
}

#[derive(Default)]
struct Temp {
    parts: [Family; 3],
    packed: Vec<[[u32; 8]; 3]>,
}
fn determinant_test<const Q: u32>(cross: V, cols: &[[u32; 8]; 3], wanted: u32) -> u32 {
    // Eight independent dot products. The largest is below 3*30000^2.
    let mut mask = 0;
    for k in 0..8 {
        let x = cross[0] * cols[0][k] + cross[1] * cols[1][k] + cross[2] * cols[2][k];
        mask |= u32::from(x % Q == wanted) << k;
    }
    mask
}
fn extend<const Q: u32>(
    s: &Stage,
    start: &Triple,
    mix: bool,
    temp: &mut Temp,
    cnt: &mut Tally,
    save: bool,
    mut later: impl FnMut(Triple),
) {
    assert_eq!(Q, s.mod1);
    let goal = if mix { 1 } else { Q - 1 };
    let mut last = 0;
    for j in 0..3 {
        temp.parts[j].fill(s, start[j], mix && j == 0);
        if temp.parts[j].g.len() > temp.parts[last].g.len() {
            last = j
        }
    }
    let i = (last + 1) % 3;
    let j = (last + 2) % 3;
    let a = &temp.parts[i];
    let b = &temp.parts[j];
    let c = &temp.parts[last];
    cnt.visits += a.v.len() as u64 * b.v.len() as u64 * c.v.len() as u64;
    temp.packed.clear();
    for chunk in c.v.chunks(8) {
        let mut cols = [[0; 8]; 3];
        for (lane, v) in chunk.iter().enumerate() {
            for w in 0..3 {
                cols[w][lane] = v[w];
            }
        }
        temp.packed.push(cols)
    }
    for (r, x) in a.v.iter().enumerate() {
        for (t, y) in b.v.iter().enumerate() {
            // Cyclically rotating the three rows preserves the determinant sign.
            let cross = std::array::from_fn(|k| {
                let u = (k + 1) % 3;
                let v = (k + 2) % 3;
                (x[u] * y[v] + Q * Q - x[v] * y[u]) % Q
            });
            for (h, batch) in temp.packed.iter().enumerate() {
                let mut mask = determinant_test::<Q>(cross, batch, goal);
                while mask != 0 {
                    let lane = mask.trailing_zeros() as usize;
                    mask &= mask - 1;
                    let mut triple = [[0; H]; 3];
                    triple[i] = a.g[r];
                    triple[j] = b.g[t];
                    triple[last] = c.g[8 * h + lane];
                    if s.old_c == 0
                        && (if mix {
                            triple.iter().all(|g| g[H - 1] == 0)
                        } else {
                            triple[0][H - 1] == 0
                        })
                    {
                        continue;
                    }
                    if s.extra_pass(&triple, mix) {
                        cnt.record(&triple, save);
                        later(triple)
                    }
                }
            }
        }
    }
}
fn search(
    steps: &[Stage],
    mix: bool,
    cache: &mut [Temp],
    tally: &mut [Tally],
    parent: Triple,
    to_do: &mut Vec<Triple>,
) {
    if steps.is_empty() {
        return;
    }

    let s = &steps[0];
    let (space, next_space) = cache.split_first_mut().unwrap();
    let (c, next_c) = tally.split_first_mut().unwrap();
    let last = steps.len() == 2;
    let next = |t| {
        if steps.len() == 9 {
            // Split work after step 3. All later stages run depth first.
            to_do.push(t);
        } else {
            search(&steps[1..], mix, next_space, next_c, t, to_do);
        }
    };
    macro_rules! dispatch {
        ($q:expr) => {
            extend::<$q>(s, &parent, mix, space, c, last, next)
        };
    }
    match s.mod1 {
        2 => dispatch!(2),
        6 => dispatch!(6),
        30 => dispatch!(30),
        48 => dispatch!(48),
        819 => dispatch!(819),
        20801 => dispatch!(20801),
        18981 => dispatch!(18981),
        2993 => dispatch!(2993),
        4097 => dispatch!(4097),
        29539 => dispatch!(29539),
        2592 => dispatch!(2592),
        _ => panic!("unsupported factor"),
    }
}
fn run(mix: bool, n: usize) {
    let steps: Vec<_> = (0..TABLE.len()).map(Stage::new).collect();
    let mut totals: [Tally; TABLE.len()] = std::array::from_fn(|_| Tally::default());
    let mut temp: [Temp; TABLE.len()] = std::array::from_fn(|_| Temp::default());
    let mut pool = vec![];
    search(&steps, mix, &mut temp, &mut totals, [[0; H]; 3], &mut pool);
    assert_eq!(pool.len() as u64, totals[2].n);
    let jobs = AtomicUsize::new(0);
    let work = || {
        let mut local: [Tally; TABLE.len()] = std::array::from_fn(|_| Tally::default());
        let mut tmp: [Temp; TABLE.len()] = std::array::from_fn(|_| Temp::default());
        let mut none = vec![];
        loop {
            let a = jobs.fetch_add(1, Ordering::Relaxed);
            if a >= pool.len() {
                break;
            }
            search(
                &steps[3..],
                mix,
                &mut tmp[3..],
                &mut local[3..],
                pool[a],
                &mut none,
            )
        }
        local
    };
    thread::scope(|scope| {
        let handles: Vec<_> = (0..n).map(|_| scope.spawn(work)).collect();
        for h in handles {
            for (dst, src) in totals.iter_mut().zip(h.join().unwrap()) {
                dst.add(src)
            }
        }
    });
    let name = if mix { "mixed" } else { "equal" };
    for (i, t) in totals.iter().enumerate() {
        let (p, h, a, b) = TABLE[i];
        println!(
            "{},{},{},{},{},{},{},{}",
            name,
            i + 1,
            p,
            h,
            a as u64 * b as u64,
            t.visits,
            t.n,
            t.sum
        );
    }
    let rows = &mut totals[TABLE.len() - 2].rows;
    rows.sort();
    for t in rows {
        print!("class,{}", name);
        for g in t.iter().flatten() {
            print!(",{}", g)
        }
        println!();
    }
    assert_eq!(totals.last().unwrap().n, 0, "unresolved class");
}
fn main() {
    let n = std::env::args()
        .nth(1)
        .map(|s| s.parse::<usize>().unwrap())
        .unwrap_or(1);
    assert!((1..=16).contains(&n));
    println!("shape,step,period,cutoff,modulus,visited,retained,checksum");
    run(true, n);
    run(false, n);
}
