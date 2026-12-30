module
public import WordBases.FoldEndsSliceFlow

/-! Uniform cubic bounds for three or more remaining gaps. All numerical constants are rational. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def cubic (x : ℝ) := x^3/25 + 1/8

theorem am_three (hx : 0 ≤ x) (hy : 0 ≤ y) : y*x^2/4 ≤ (x+y)^3/27 := by
  linarith only [mul_nonneg (sq_nonneg (x-2*y)) (show 0 ≤ 4*x+y by positivity)]

theorem cubic_base (low : z ≤ 1/512) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y * (x^2/4+27*z) + 2*z*8 ≤ cubic (x+y) := by
  have h : 0 ≤ (x+y-5/2)^2*(x+y+5) := by positivity
  unfold cubic
  linarith only [am_three hx hy,h,mul_le_mul_of_nonneg_left low hy,low,hx,hy]

theorem slope_three (hy : 0 ≤ y) (e : x+y ≤ 11/2) (hx : 0 ≤ x) :
    0 ≤ (1-y)*x+3*y := by
  rcases le_total y 1 with h|h
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr h) hx) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr h),sq_nonneg (y-7/4)]

theorem cubic_next (low : z ≤ 1/512) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x+y ≤ 11/2) :
    y*cubic x + 2*z*8 ≤ cubic (x+y) := by
  have h : 0 ≤ (y-21/20)^2*(y+21/10) := by positivity
  have g := mul_nonneg (slope_three hy e hx) (sq_nonneg x)
  unfold cubic
  linarith only [h,g,low,hy,mul_nonneg hx (sq_nonneg y)]

theorem cubic_lt (hx : 0 ≤ x) (h : x ≤ 11/2) :
    cubic x + 24/512 < 2+x := by
  have q : x^2 ≤ (11/2:ℝ)^2 := by nlinarith
  unfold cubic
  linarith only [h,mul_le_mul_of_nonneg_left q hx]

theorem cubic_mono (hx : 0 ≤ x) (h : x ≤ y) : cubic x ≤ cubic y := by
  unfold cubic
  exact add_le_add_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h _) (by norm_num)) _

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
