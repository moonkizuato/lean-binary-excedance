module
public import WordBases.FoldAdvanceMajorant

/-! Two successive one-row steps cost at most five times the squared weight, measured against the envelope. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem paired (p : Light n z) (hx : 0 ≤ x) (hy : 1/4 ≤ y) (hc : 0 ≤ C)
    (hd : 0 ≤ D) (hv : 0 ≤ v) (e : L+D=y) (m₀ : 3/8 * roof x < A)
    (b : W ≤ 2*roof x) (w₀ : 0 ≤ W) (g : R ≤ 9/8*roof (x+y)) :
    L*A + 4*1*z*(D+v)*W + 4*(1*z)^2*R + (D/4+C)*A ≤
      (y+C)*(A+v/4*W)+5*z^2*roof (x+y) := by
  have r₀ : 4*z*W ≤ 3/4*A := by
    linarith only [m₀,mul_le_mul_of_nonneg_left b p.pos.le,roof_pos hx,
      mul_le_mul_of_nonneg_right p.low (roof_pos hx).le]
  have s₀ : 4*z ≤ (y+C)/4 := by linarith only [p.low,hy,hc]
  linarith only [mul_le_mul_of_nonneg_left r₀ hd,
    mul_le_mul_of_nonneg_right s₀ (mul_nonneg hv w₀),
    mul_le_mul_of_nonneg_left g (sq_nonneg z),congrArg (· * A) e,
    mul_nonneg (sq_nonneg z) (roof_pos (show 0 ≤ x+y by linarith only [hx,hy])).le]

theorem both_caps (z : ℝ) (g : i < k) (k₁ : k < n) :
    2 * roof (SparseEnds.distance z n k) ≤ 2 * roof (SparseEnds.distance z n i) :=
  mul_le_mul_of_nonneg_left (roof_mono (distance_nonneg z k₁)
    (by rw [shift_distance z n g];exact le_add_of_nonneg_right (by positivity))) (by norm_num)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
