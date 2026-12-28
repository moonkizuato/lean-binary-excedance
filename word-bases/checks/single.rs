// A check independent of single.cpp. Build the B columns by appending
// actual bits at offset 840. Quotient the remaining rows over F2 and F3,
// then test the determinant modulo 2^31-1 by cross multiplication.
// The driver checks each reported set over Z and compares the exact lists.
use std::io::{self, Write};

const PRIME: u64 = 2_147_483_647;
const PREC: u64 = 6 * PRIME;
const OFFSET: usize = 840;
const MAX: usize = 8;
const CAP: usize = 93;
type Row = [u64; MAX];

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn blocks(w: usize, k: usize, width: usize) -> Row {
    let mut v = [0; MAX];
    v[0] = 1;
    for h in 1..=w {
        for t in (1..width.min(h+1)).rev() {
            v[t] = (v[t]+(h+1-t) as u64*v[t-1]) % PREC;
        }
        if h==k {
            for (t, value) in v.iter_mut().enumerate().take(width.min(h+1)) {
                *value = (*value * (h+1-t) as u64) % PREC;
            }
        }
    }
    v
}

#[derive(Clone, Copy, Default)]
struct Key {
    id: usize,
    odd: u8,
    pos: u8,
    neg: u8,
}

impl Key {
    fn reduce(self, base: Key, two: u8, three: u8) -> Key {
        let odd = if self.odd & two != 0 { self.odd ^ base.odd } else { self.odd };
        if (self.pos | self.neg) & three == 0 {
            return Key { odd, ..self };
        }
        let (p, n) = if (self.pos ^ base.pos) & three == 0 {
            (base.neg, base.pos)
        } else {
            (base.pos, base.neg)
        };
        let a = !(self.pos | self.neg);
        let b = !(p | n);
        let pos = (a & p) | (b & self.pos) | (self.neg & n);
        let neg = (a & n) | (b & self.neg) | (self.pos & p);
        Key { id: self.id, odd, pos, neg }
    }
}

fn rows(n: usize) -> (Vec<Row>, Vec<Key>) {
    let mut lcm = 1;
    let mut rows = Vec::new();
    let mut order = Vec::new();
    for i in 0..n {
        lcm *= (i+1) / gcd(lcm, i+1);
        for k in 0..lcm {
            if lcm % (k+1) != 0 { continue; }
            let v = blocks(OFFSET+i, k, n);
            let mut row = [0; MAX];
            let mut key = Key { id: rows.len(), ..Default::default() };
            // Local B columns in descending order of degree.
            for j in 0..=i {
                let c = n-1-i+j;
                row[c] = v[j] % PRIME;
                if v[j] % 2 == 1 { key.odd |= 1 << c; }
                if v[j] % 3 == 1 { key.pos |= 1 << c; }
                if v[j] % 3 == 2 { key.neg |= 1 << c; }
            }
            assert_ne!(key.odd, 0);
            assert_ne!(key.pos | key.neg, 0);
            rows.push(row);
            order.push((k, i, key));
        }
    }
    assert!(rows.len() <= CAP);
    order.sort_unstable_by_key(|&(k, i, _)| (k, i));
    (rows, order.into_iter().map(|(_, _, t)| t).collect())
}

struct Test<'a, W: Write> {
    width: usize,
    rows: Vec<Row>,
    basis: [Row; MAX],
    pivot: [usize; MAX],
    selected: [usize; MAX],
    visits: [u64; MAX+1],
    hits: u64,
    sink: &'a mut W,
}

fn mp(a: u64, b: u64) -> u64 { (a*b) % PRIME }

impl<W: Write> Test<'_, W> {
    fn visit(&mut self, depth: usize, open: &[Key], prod: u64, den: u64) {
        self.visits[depth] += 1;
        let need = self.width - depth;
        let mut child = [Key::default(); CAP];
        for j in 0..=open.len()-need {
            let key = open[j];
            let mut len = 0;
            if need > 1 {
                let two = key.odd & key.odd.wrapping_neg();
                let nz = key.pos | key.neg;
                let three = nz & nz.wrapping_neg();
                for &v in &open[j+1..] {
                    let z = v.reduce(key, two, three);
                    if z.odd != 0 && z.pos | z.neg != 0 {
                        child[len] = z;
                        len += 1;
                    }
                }
                if len + 1 < need { continue; }
            }
            let mut row = self.rows[key.id];
            // No division. At stage t multiply the new row by pivot t
            // and subtract a multiple of that pivot row. All operands
            // are below 2^31, so the numerator is below 2^63.
            for t in 0..depth {
                let col = self.pivot[t];
                let a = self.basis[t][col];
                let b = row[col];
                for (r, &u) in row.iter_mut().zip(&self.basis[t]).take(self.width) {
                    *r = (a * *r + PRIME*PRIME - b*u) % PRIME;
                }
            }
            let Some(col) = row.iter().position(|&v| v != 0) else { continue };
            let diag = row[col];
            self.selected[depth] = key.id;
            if need == 1 {
                self.visits[depth+1] += 1;
                // Up to sign the last pivot equals det times den.
                if diag == den || diag + den == PRIME {
                    self.hits += 1;
                    let mut ids = self.selected;
                    ids[..self.width].sort_unstable();
                    write!(self.sink, "set").unwrap();
                    for a in &ids[..self.width] {
                        write!(self.sink, ",{a}").unwrap();
                    }
                    writeln!(self.sink).unwrap();
                }
            } else {
                self.pivot[depth] = col;
                self.basis[depth] = row;
                // prod is the product of the earlier pivots. den is
                // the product of the earlier row scaling factors.
                self.visit(depth+1, &child[..len], mp(prod, diag), mp(den, prod));
            }
        }
    }
}

fn main() {
    let n: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!((1..=MAX).contains(&n));
    let (rows, start) = rows(n);
    let mut sink = io::BufWriter::new(io::stdout().lock());
    writeln!(sink, "width,{n},{}", rows.len()).unwrap();
    let mut state = Test {
        width: n, rows, basis: [[0; MAX]; MAX], pivot: [0; MAX],
        selected: [0; MAX], visits: [0; MAX+1], hits: 0, sink: &mut sink,
    };
    state.visit(0, &start, 1, 1);
    write!(state.sink, "visited").unwrap();
    for a in &state.visits[..=n] { write!(state.sink, ",{a}").unwrap(); }
    writeln!(state.sink, "\nhits,{}", state.hits).unwrap();
    state.sink.flush().unwrap();
}
