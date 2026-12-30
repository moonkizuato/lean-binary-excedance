module
public import WordBases.FoldQuartetResidual

/-! Keep the parity defect at the first crossing. Its range suffices to determine the cubic term uniquely. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

abbrev rad := root 2 3
def linearOne := 2+2*rad/9
def cubicOne := 4*rad/27

theorem rad_square : rad^2=3 :=
  (root_spec (by decide : 0 < 2) (by norm_num : (0:ℝ) < 3)).2

theorem rad_interval : 3/2 < rad ∧ rad < 2 := by
  have e := small_junction
  rw [junction_one] at e
  unfold rad
  constructor <;> linarith only [e]

theorem first_identity (x z : ℝ) :
    balanceDefect x z =
      (4*rad+2*(4-initial)*z)*(x+initial*z-junction 1-(linearOne*z^2+cubicOne*z^3)) -
      32/27*z^4 + (x+initial*z-junction 1-2*z^2)^2 := by
  rw [balanceDefect,linearOne,cubicOne,initial,junction_one]
  change (x+4*z-2*z^2)^2-4*(2+x) =
    (4*rad+2*(4-(8+2*(2+2*rad))/3)*z)*
      (x+(8+2*(2+2*rad))/3*z-(2+2*rad)-((2+2*rad/9)*z^2+4*rad/27*z^3))-
      32/27*z^4+(x+(8+2*(2+2*rad))/3*z-(2+2*rad)-2*z^2)^2
  have e := rad_square
  linarith only [e,congrArg (fun y => y*z) e,congrArg (fun y => y*z^2) e,
    congrArg (fun y => y*z^3) e,congrArg (fun y => y*z^4) e]

theorem first_residual (s : Switch n 1 z) (low : z ≤ 1/32) (hn : 3 ≤ n) :
    |scaled n z+initial*z-junction 1-(linearOne*z^2+cubicOne*z^3)| ≤ z^4 ∧
    |scaled n z+initial*z-junction 1| ≤ 4*z^2 := by
  obtain ⟨l,u⟩ := endpoint_residual s low hn
  obtain ⟨p,q⟩ := endpoint_shift s low hn
  have v : 5 ≤ 4*rad+2*(4-initial)*z := by
    linarith only [rad_interval.1,low,mul_le_mul_of_nonneg_right initial_bounds.2.le s.pos.le]
  have t := pow_le_pow_left₀ (sub_pos.mpr p).le (show
      scaled n z+initial*z-junction 1-2*z^2 ≤ 2*z^2 by linarith only [q]) 2
  have k := first_identity (scaled n z) z
  refine ⟨?_,abs_le.mpr ⟨by linarith only [p,sq_nonneg z],q.le⟩⟩
  apply le_of_mul_le_mul_left _ (show 0 < 4*rad+2*(4-initial)*z by linarith only [v])
  rw [← abs_of_pos (show 0 < 4*rad+2*(4-initial)*z by linarith only [v]),← abs_mul,
    abs_of_pos (show 0 < 4*rad+2*(4-initial)*z by linarith only [v])]
  apply abs_le.mpr
  constructor <;> linarith only [l,u,t,k,mul_le_mul_of_nonneg_right v (pow_nonneg s.pos.le 4),
    sq_nonneg (scaled n z+initial*z-junction 1-2*z^2),pow_pos s.pos 4]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
