module
public import WordBases.FoldGrowingTheorem

/-! A reserve for the two boundaries. The remaining allowance is quadratic in the weight and linear in the number of internal links. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def bound (z x : ℝ) (m : ℕ) :=
  max (term x (m+1)) (roof x/2)+5*(m:ℝ)*z^2*roof x

theorem contribution (hz : 0 < z) : Lift z 1 z :=
  ⟨hz,le_rfl,by norm_num,one_mul _⟩

theorem half_le (hx : 0 ≤ x) (z : ℝ) (m : ℕ) :
    roof x/2 ≤ bound z x m :=
  (le_max_right ..).trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (roof_pos hx).le))

theorem bound_mono (hx : 0 ≤ x) (q : x ≤ y) (z : ℝ) (m : ℕ) :
    bound z x m ≤ bound z y m :=
  add_le_add (max_le_max (term_le hx q _) (by linarith only [roof_mono hx q]))
    (mul_le_mul_of_nonneg_left (roof_mono hx q) (by positivity))

theorem append_link (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) (m : ℕ) :
    y * bound z x m + 5*z^2*roof (x+y) ≤ bound z (x+y) (m+1) := by
  have a : y * max (term x (m+1)) (roof x/2) ≤
      max (term (x+y) (m+1+1)) (roof (x+y)/2) := by
    rw [mul_max_of_nonneg _ _ hy]
    exact max_le_max (product_step hx hy _) (by linarith only [roof_step hx hy])
  unfold bound
  rw [Nat.cast_succ]
  linarith only [a,mul_le_mul_of_nonneg_left (roof_step hx hy)
    (show 0 ≤ (m:ℝ)*z^2 by positivity)]

theorem append_credit (hz : 0 < z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ C) (m : ℕ) :
    (y+C) * bound z (x+2*z) m + 5*z^2*roof (x+y) ≤
      bound z (x+y+C+2*z) (m+1) := by
  have e : x+y+C+2*z=x+2*z+(y+C) := by ring
  rw [e]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (roof_mono (add_nonneg hx hy) (by linarith only [hc,hz])) (by positivity))).trans
      (append_link (by positivity) (add_nonneg hy hc) z m)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
