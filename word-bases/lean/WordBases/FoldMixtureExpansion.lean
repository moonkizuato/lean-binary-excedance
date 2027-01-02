module
public import WordBases.FoldMixtureConstant

/-! At every complete cell the least variation has a linear term, a harmonic term, and a periodic fluctuation. The explicit finite estimate does not require the limiting constant. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def approximation (m : ℕ) : ℝ :=
  70/27*((m:ℝ)-67500)-(961/27)*harmonicTail m+residual3 m/27

theorem exact_remainder (h : 67500 ≤ m) :
    variation follow (beginCell m)-approximation m+drift m =
      62/27*(forecast (beginCell m) 2-(m:ℝ))-31/54*residual3 m/m := by
  rw [price_identity h,approximation,drift,trend,residual3]
  ring

theorem endpoint_loss (h : 67500 ≤ m) :
    |62/27*(forecast (beginCell m) 2-(m:ℝ))| ≤ 17/(m:ℝ) := by
  have a : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [le_div_iff₀ a,← abs_of_pos a,← abs_mul,abs_of_pos a,abs_le]
  have b := begin_spacing h
  constructor <;> linarith only [b.2,mul_nonneg a.le b.1]

theorem residual_loss (h : 67500 ≤ m) : |31/54*residual3 m/m| ≤ 15/(m:ℝ) := by
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
  exact div_le_div_of_nonneg_right (scaled_residue h) (Nat.cast_nonneg _)

theorem approximation_bound (h : 67500 ≤ m) :
    |variation follow (beginCell m)-approximation m| < 1/2000 := by
  have e : (16:ℝ)/m ≤ 16/67500 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast h)
  have l := abs_le.mp (endpoint_loss h)
  have r := abs_le.mp (residual_loss h)
  have t := abs_le.mp (small_drift h)
  have d := exact_remainder h
  rw [abs_lt]
  simp only [div_eq_mul_inv] at l r t e d
  constructor <;> linarith only [l,r,t,e,d]

theorem expansion (h : 67500 ≤ m) :
    |variation follow (beginCell m)-approximation m-remainderConstant| ≤ 48/(m:ℝ) := by
  have l := abs_le.mp (endpoint_loss h)
  have r := abs_le.mp (residual_loss h)
  have t := abs_le.mp (drift_constant h)
  have d := exact_remainder h
  rw [abs_le]
  simp only [div_eq_mul_inv] at l r t d ⊢
  constructor <;> linarith only [l,r,t,d]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
