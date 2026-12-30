module
public import WordBases.FoldShiftedWitness

/-! Two applications of Bernoulli give one quadratic error term for every integer exponent. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem power_gap (hx : 0 < x) (hy : 0 ≤ y) (k : ℕ) (p : (k+1:ℝ)*(x-y) ≤ u) :
    x^(k+1) ≤ y^(k+1)+u*x^k := by
  have h := weighted hx hy k
  have g := mul_le_mul_of_nonneg_right p (pow_pos hx k).le
  rw [pow_succ' x k]
  linarith only [h,g]

theorem two_powers (hz : 0 < z) (hx : 0 < x) (hy : 0 ≤ y) (m : ℕ)
    (p : (m+2:ℝ)*(x-y) ≤ 4*z) :
    x^(m+2) ≤ y^(m+2)+4*z*y^(m+1)+16*z^2*x^m := by
  have a : (m+1:ℝ)*(x-y) ≤ 4*z := by
    by_cases e : x ≤ y
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr e)).trans (by positivity)
    linarith only [p,e]
  have u := power_gap hx hy m a
  have v := power_gap hx hy (m+1) (by push_cast;linarith only [p] :
    ((↑(m+1:ℕ):ℝ)+1)*(x-y) ≤ 4*z)
  linarith only [v,mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 4*z)]

theorem product_credit (hz : 0 < z) (low : z ≤ 1/4) (q : 0 ≤ y)
    (hr : ((r:ℝ)+1)*z ≤ 1)
    (l : y+2*z-((r:ℝ)+1)*z^2 ≤ u) (v₁ : v=y+2*z-z^2) :
    y^2+4*z*y ≤ u*v+((r:ℝ)+2)*y*z^2 := by
  have a : 0 ≤ 2*z-((r:ℝ)+1)*z^2 := by
    linarith only [hz,mul_le_mul_of_nonneg_right hr hz.le]
  have b : 0 ≤ 2*z-z^2 := by nlinarith only [hz,low]
  have p : 0 ≤ v := by linarith only [b,v₁,q]
  have w := mul_le_mul_of_nonneg_right l p
  subst v
  linarith only [w,mul_nonneg a b]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
