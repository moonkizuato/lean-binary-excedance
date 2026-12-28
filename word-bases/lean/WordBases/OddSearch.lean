module
public import WordBases.GapDichotomy

/-! Finite arithmetic for ruling out an odd first coordinate. The
backward search is conservative. At depth zero an unresolved node fails. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace FilterOdd

def capB (k : ℕ) := tri (k+1)
def capC (k : ℕ) := tetra (k+1) + tri k * capB k

def low (k : ℕ) (p : Row) : ℤ :=
  p.1 + min p.2.1 (p.2.1 * capB k) + min 0 (p.2.2 * capC k)

def forms (x w : Row) : Row × Row :=
  ((x.2.2*w.2.1-x.2.1*w.2.2,-x.2.2*w.1,x.2.1*w.1),
   (x.2.1+w.2.1,-w.1,0))

def branch (m : ℤ) (f g : Row) : Row := plus (scaleRow m f) g

def strict (k : ℕ) (m : ℤ) (f g : Row) : Bool :=
  decide (0 < low k (branch m f g)) && decide (0 < low k (diff (scaleRow m f) g))

def stop (k : ℕ) (m : ℤ) (f g : Row) : Bool :=
  strict k m f g || strict k (-m) f g

def seedTest (m : ℤ) (f g : Row) : Bool :=
  let a := dot (3,3,1) f
  let b := dot (3,3,1) g
  decide (m*|a| > |b|) || decide (b%a ≠ 0)

def steps (k : ℕ) := (List.range (k+1)).filter fun i =>
  decide (2 ≤ i ∧ (i%6=0 ∨ i%6=2))

def walk (m : ℤ) : ℕ → ℕ → Row → Row → Bool
  | 0, _, _, _ => false
  | d+1, k, f, g =>
    stop k m f g || (seedTest m f g &&
      (steps k).all fun i => walk m d i (pull i f) (pull i g))

def depth := 64

def high (p : Row) : Bool :=
  decide (0 < p.2.2 ∧ 0 ≤ 2*p.2.1+64*p.2.2 ∧ 0 < 6*p.1+195*p.2.1+4160*p.2.2)

def strong (m : ℤ) (x w : Row) : Bool :=
  let (f,g) := forms x w
  high (branch m f g) && high (diff (scaleRow m f) g) && walk m depth 64 f g

def lower (m : ℕ) (x w : Row) : Bool :=
  (List.range (2*m+1)).all fun i =>
    let t := (i:ℤ)-m
    decide ((1-x.2.2*t)%x.2.1 ≠ 0) ||
    decide ((((forms x w).1.1*t-(forms x w).2.1)%(x.2.1*w.1)) ≠ 0)

def test (x w : Row) : Bool :=
  let m := if x.2.1=7 then 16 else 144
  lower m x w && strong m x w

def certify (l : List ℕ) : Bool :=
  test (follow (0,1,1) l) (follow (2,3,2) l)

end FilterOdd

end WordBases.Window.Head
