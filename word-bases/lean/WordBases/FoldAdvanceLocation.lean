module
public import WordBases.FoldAdvanceRelative

/-! The two winning ranks locate the shifted junction to quadratic order, uniformly through the whole cubic prefix. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def width (r : ℕ) := 15*((r:ℝ)+2)^2

theorem factor_range (hr : 2 ≤ r) (p : Light n z)
    (a : |scaled n z-junction r| < 1/2) :
    8 ≤ 3*(r:ℝ)+4 ∧ shifted n z ≤ 3*(r:ℝ)+4 ∧ junction r ≤ 3*(r:ℝ)+4 := by
  have d : (2:ℝ) ≤ r := by exact_mod_cast hr
  have j := junction_high (by omega : 0 < r)
  unfold shifted
  refine ⟨?_,?_,?_⟩ <;> linarith only [d,j,(abs_lt.mp a).2,p.low]

theorem at_tie (hr : 2 ≤ r) (s₀ : Switch n r z) (p : Light n z)
    (a : |scaled n z-junction r| < 1/2) :
    |shifted n z-junction r| ≤ width r*z^2 := by
  have h := (margin_at_switch hr a).2
  have hx : 0 < shifted n z := by linarith only [h,scaled_le_shifted n p.pos]
  obtain ⟨b,c,d⟩ := factor_range hr p a
  obtain ⟨D₀,u,g,left,right⟩ := common_factor (by omega : 0 < r) hx b c d
  have l := compare_power p h s₀.left (by omega : 2 ≤ r+1)
  have v := compare_power p h s₀.right hr
  rw [Nat.cast_succ] at v
  have t : (5*(r:ℝ)+13)*(3*r+4) ≤ width r := by
    unfold width
    linarith only [Nat.cast_nonneg (α:=ℝ) r]
  have q := mul_le_mul_of_nonneg_right t (mul_nonneg (sq_nonneg z) u.le)
  have f := mul_le_mul_of_nonneg_left left (show 0 ≤ (5*(r:ℝ)+13)*z^2 by positivity)
  have w₀ := mul_le_mul_of_nonneg_left right (show 0 ≤ (5*(r:ℝ)+8)*z^2 by positivity)
  have y : 0 ≤ (3*(r:ℝ)+4)*z^2*D₀ := by positivity
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ u
  · linarith only [v,f,q,g]
  linarith only [l,w₀,q,y,g]

theorem location (hr : 2 ≤ r) (e : size r ≤ n) :
    |shifted n (threshold n r)-junction r| ≤ width r*(threshold n r)^2 := by
  have a : 0 < r := by omega
  obtain ⟨s₀,p,_⟩ := cubic_switch a e
  exact at_tie hr s₀ p (cubic_location a e)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
