module
public import WordBases.FoldEndsMany
public import Mathlib.Algebra.Order.Ring.Pow

/-! Equal gaps give the largest product at fixed total length. A one-variable form of Bernoulli suffices. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

def term (x : ℝ) (k : ℕ) := (x / (k:ℝ)) ^ k

theorem term_zero (x : ℝ) : term x 0 = 1 := by simp [term]

theorem term_one (x : ℝ) : term x 1 = x := by simp [term]

theorem term_nn (hx : 0 ≤ x) (k : ℕ) : 0 ≤ term x k := by
  unfold term
  positivity

theorem term_le (hx : 0 ≤ x) (h : x ≤ y) (k : ℕ) : term x k ≤ term y k :=
  pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)) k

theorem weighted (hu : 0 < u) (hv : 0 ≤ v) (k : ℕ) :
    ((k+1:ℝ)*v-(k:ℝ)*u)*u^k ≤ v^(k+1) := by
  have h := one_add_mul_le_pow (a:=v/u-1) (by linarith [div_nonneg hv hu.le]) (k+1)
  rw [show 1+(v/u-1)=v/u by ring,div_pow,le_div_iff₀ (by positivity),Nat.cast_succ] at h
  apply le_trans _ h
  rw [pow_succ]
  exact le_of_eq (by field_simp; ring)

theorem product_step (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    y * term x k ≤ term (x+y) (k+1) := by
  rcases k with _|k
  · rw [term_zero,term_one,mul_one]
    linarith
  rcases hx.eq_or_lt with e|h
  · subst x
    simpa [term] using term_nn hy (k+1+1)
  have l : (0:ℝ) < ↑(k+1:ℕ) := by positivity
  have p := weighted (div_pos h l) (show 0 ≤ (x+y)/↑(k+1+1:ℕ) by positivity) (k+1)
  have e : ((↑(k+1:ℕ)+1:ℝ)*((x+y)/↑(k+1+1:ℕ))-↑(k+1:ℕ)*(x/↑(k+1:ℕ)))=y := by
    rw [Nat.cast_succ (k+1)]
    field_simp
    ring
  rw [e] at p
  exact p

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
