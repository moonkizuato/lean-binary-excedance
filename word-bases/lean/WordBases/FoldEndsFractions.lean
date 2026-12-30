module
public import WordBases.FoldEndsTies

/-! Any reduced positive rational at the first tie must have numerator one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

variable {m u : ℕ}

theorem clear_rate (hb : 0 < b) (hi : 0 < i) (a : ℕ) :
    (b:ℝ)^2*rate (a/(b:ℝ)) i = a * ((2*b+(i-1)*a:ℕ):ℝ) := by
  have f : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  rw [rate,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi]
  push_cast
  field_simp

theorem clear_side (hb : 0 < b) (hn : 3 ≤ n) (a : ℕ) :
    (b:ℝ)^2*side (a/(b:ℝ)) n = ((2*b^2+(n-1)*a^2:ℕ):ℝ) := by
  have f : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  rw [side,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  field_simp

def splitNumerator (a b n : ℕ) :=
  a^2*((2*b+(lower n-1)*a)*(2*b+(higher n-1)*a))

def sideNumerator (a b n : ℕ) :=
  (2*b^2+(n-1)*a^2)*b^2

theorem clear_gap (hb : 0 < b) (hn : 3 ≤ n) (a : ℕ) :
    (b:ℝ)^4 * (splitValue (a/(b:ℝ)) n - side (a/(b:ℝ)) n) =
      (splitNumerator a b n:ℝ)-sideNumerator a b n := by
  obtain ⟨p,q,_⟩ := halves hn
  rw [splitValue,splitNumerator,sideNumerator,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,
    ← clear_side hb hn,Nat.cast_pow]
  have e := congrArg₂ (fun x y : ℝ => x*y) (clear_rate hb p a) (clear_rate hb q a)
  linarith only [e]

theorem integer_equality (hb : 0 < b) (hn : 3 ≤ n) (a : ℕ) :
    splitValue (a/(b:ℝ)) n=side (a/(b:ℝ)) n ↔ splitNumerator a b n=sideNumerator a b n := by
  have g : (b:ℝ)^4 ≠ 0 := by positivity
  rw [← sub_eq_zero,← mul_eq_zero_iff_left g,clear_gap hb hn a,sub_eq_zero,Nat.cast_inj]

theorem numerator_one (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ n) (h : a.Coprime b)
    (tie : splitValue (a/(b:ℝ)) n = side (a/(b:ℝ)) n) : a=1 := by
  have e := (integer_equality hb hn a).mp tie
  have d : a^2 ∣ sideNumerator a b n := by rw [← e,splitNumerator];exact dvd_mul_right ..
  have r := (h.pow 2 2).dvd_of_dvd_mul_right d
  have f : a^2 ∣ 2*b^2 := (Nat.dvd_add_left (dvd_mul_left (a^2) (n-1))).mp r
  have u : a^2 ≤ 2 := Nat.le_of_dvd (by decide) ((h.pow 2 2).dvd_of_dvd_mul_right f)
  nlinarith

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
