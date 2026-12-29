module
public import WordBases.FoldSpacePieces

/-! Lower comparison for the two-step recurrence. A quadratic violation multiplies the lower bound every two steps. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z : K} {k : ℕ}

theorem multiplier {c d x : K} (hk : 0<k) (hc : 0≤c) (hx : 0 < x)
    (init : c≤1) (start : c*x ≤ (k:K)*z^2) (hd : 1≤d)
    (gain : d*x^2 ≤ (k:K)*z^2*x+2*z^2) (m : ℕ) :
    c*d^(m/2)*x^m ≤ blocks z k m := by
  have p : 0 ≤ d := le_trans zero_le_one hd
  induction m using Nat.twoStepInduction with
  | zero => simpa [blocks] using init
  | one => simpa [blocks] using start
  | more m f g =>
    have up : c*d^(m/2)*x^(m+1) ≤ blocks z k (m+1) := by
      refine le_trans ?_ g
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by omega)) hc)
        (pow_nonneg hx.le _)
    rw [blocks]
    calc
      _ = (d*x^2)*(c*d^(m/2)*x^m) := by
        rw [show (m+2)/2=m/2+1 by omega,pow_succ d,pow_add x m 2]
        ring
      _ ≤ ((k:K)*z^2*x+2*z^2)*(c*d^(m/2)*x^m) :=
        mul_le_mul_of_nonneg_right gain (by positivity)
      _ = (k:K)*z^2*(c*d^(m/2)*x^(m+1))+2*z^2*(c*d^(m/2)*x^m) := by
        rw [pow_succ x]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left up (by positivity))
        (mul_le_mul_of_nonneg_left f (by positivity))

theorem bernoulli {d : K} (h : 1≤d) (m : ℕ) :
    1+(m:K)*(d-1) ≤ d^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,pow_succ]
    have x := mul_le_mul_of_nonneg_right ih (le_trans zero_le_one h)
    nlinarith only [x,mul_nonneg (Nat.cast_nonneg (α:=K) m) (sq_nonneg (d-1))]

theorem unbounded (arch : ∀ x : K, ∃ n : ℕ, x<n) {d : K} (hd : 1<d) (A : K) :
    ∃ n : ℕ, A < d^n := by
  obtain ⟨m,h⟩ := arch (A/(d-1))
  refine ⟨m,lt_of_lt_of_le ?_ (bernoulli hd.le m)⟩
  have r := (div_lt_iff₀ (sub_pos.mpr hd)).mp h
  linarith only [r]

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
