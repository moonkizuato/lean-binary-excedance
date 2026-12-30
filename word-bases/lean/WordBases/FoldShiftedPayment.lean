module
public import WordBases.FoldShiftedBudget

/-! The loss at a link pays for all adjacent isolated one-row steps. A remaining fraction pays for the preceding link in the induction. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem pay (h : Fine B n z) (a : 0 ≤ u) (b : 0 ≤ v) (g : 0 ≤ C)
    (l : reserve B/ceiling B ≤ x) (p : 2*reserve B ≤ y) :
    x*y + 4*z*ceiling B*(u+v) + C*y + reserve B*u ≤
      (x+u+C)*(y+reserve B*v) := by
  have e := reserve_pos B
  have d : 4*z*ceiling B+reserve B ≤ y := by linarith only [p,h.first]
  have t : 4*z*ceiling B ≤ (x+u+C)*reserve B :=
    h.second.trans (mul_le_mul_of_nonneg_right (by linarith only [a,g,l]) e.le)
  linarith only [mul_le_mul_of_nonneg_right d a,mul_le_mul_of_nonneg_right t b]

def fee (B : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (ceiling B+1)*fee B k+4*ceiling B

theorem fee_nn (B r : ℕ) : 0 ≤ fee B r := by
  have := ceiling_pos B
  induction r with
  | zero => rw [fee]
  | succ k ih => rw [fee]; positivity

theorem charge (a : 0 ≤ x) (b : 0 ≤ y) (m : y ≤ ceiling B+1)
    (r : ℕ) :
    y*(term x r+fee B r*z^2)+4*z^2*ceiling B ≤
      term (x+y) (r+1)+fee B (r+1)*z^2 := by
  conv_rhs => rhs; lhs; rw [fee]
  have F := mul_nonneg (fee_nn B r) (sq_nonneg z)
  linarith only [product_step a b r,mul_le_mul_of_nonneg_right m F]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
