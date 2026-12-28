module
public import WordBases.NoSlide
public import Mathlib.Tactic.Linarith

/-! Ordinary coefficients in decreasing degree. Appending 1 fixes these
coordinates. Appending 0 acts by a triangular integer matrix. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

abbrev Row := ℤ × ℤ × ℤ

def tri : ℕ → ℤ
  | 0 => 0
  | n+1 => tri n + n

def tetra : ℕ → ℤ
  | 0 => 0
  | n+1 => tetra n + tri n

def second : ℕ → ℤ
  | 0 => 0
  | n+1 => second n + (n+1:ℤ)*tri (n+1)

theorem twice (n : ℕ) : 2*tri n = (n:ℤ)*(n-1:ℤ) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri]
    push_cast
    linarith

theorem common (n : ℕ) : 3*tetra (n+1) = (n+1:ℤ)*tri n := by
  induction n with
  | zero => simp [tetra,tri]
  | succ n ih =>
    rw [tetra,tri]
    push_cast
    linarith [twice n]

theorem coefficient (n : ℕ) :
    2*second n = tri n*tri (n+1)+tetra (n+1) := by
  induction n with
  | zero => simp [second,tri,tetra]
  | succ n ih =>
    rw [second,tetra]
    simp only [tri] at ih ⊢
    push_cast
    linarith

def place (h : ℕ) (v : V) : Row :=
  (v.1, tri (h+1)*v.1-v.2.1, second h*v.1-tri h*v.2.1+v.2.2)

def lead (h n : ℕ) := place h (rowAt h n)

def gap (k : ℕ) (v : Row) : Row :=
  ((k+1:ℤ)*v.1, tri (k+1)*v.1 + k*v.2.1,
    tetra (k+1)*v.1 + tri k*v.2.1 + (k-1:ℤ)*v.2.2)

def det (x y z : Row) : ℤ :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) + x.2.1*(y.2.2*z.1-y.1*z.2.2) +
  x.2.2*(y.1*z.2.1-y.2.1*z.1)

theorem place_det (h : ℕ) (x y z : V) :
    det (place h x) (place h y) (place h z) = -vol x y z := by
  simp only [det,place,vol,pos,neg]
  push_cast
  ring

theorem lead_det (h x y z : ℕ) :
    det (lead h x) (lead h y) (lead h z) = -minor h x y z :=
  place_det h _ _ _

theorem lead_one {h n : ℕ} (ok : wt n ≤ h) :
    lead (h+1) (2*n+1) = lead h n := by
  simp only [lead,place,rowAt,B_odd,B_above (show wt n+1<h+1+1 by omega),
    Nat.add_sub_cancel,mul_zero,zero_add,second,tri]
  push_cast
  apply Prod.ext
  · rfl
  apply Prod.ext <;> simp only <;> ring

theorem lead_zero {h : ℕ} (n : ℕ) (posH : 0<h) :
    lead h (2*n) = gap h (lead h n) := by
  simp only [lead,place,rowAt,B_even,gap]
  push_cast
  rw [Nat.cast_sub (show 1≤h from posH),Nat.cast_one]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · simp only
    ring
  · simp only
    have hx := congrArg (fun z : ℤ => z * (B n (h+1) : ℤ)) (coefficient h)
    linarith

end WordBases.Window.Head
