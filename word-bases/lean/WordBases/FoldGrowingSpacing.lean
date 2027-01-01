module
public import WordBases.FoldGrowingRatios

/-! Uniform separation and linear size bounds for all positive limiting junctions. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem junction_ratio (hr : 2 ≤ r) :
    junction r = ((r:ℝ)+1)*ratio r ^ r := by
  rw [junction_formula hr,ratio,div_pow,Nat.cast_succ,pow_succ']
  ring

theorem junction_high (hr : 0 < r) : junction r ≤ 3*((r:ℝ)+1) := by
  rcases eq_or_lt_of_le (by omega : 1 ≤ r) with h|h
  · subst r
    norm_num
    exact small_junction.2.le
  rw [junction_ratio h]
  linarith only [mul_le_mul_of_nonneg_left (ratio_high hr)
    (show (0:ℝ) ≤ r+1 by positivity)]

theorem junction_low (hr : 2 ≤ r) : 2*((r:ℝ)+1) ≤ junction r := by
  rw [junction_ratio hr]
  linarith only [mul_le_mul_of_nonneg_left (ratio_low (by omega : 0 < r))
    (show (0:ℝ) ≤ r+1 by positivity)]

theorem junction_step (hr : 2 ≤ r) : junction r+2 ≤ junction (r+1) := by
  have u₀ : 0 < r := by omega
  have d := mul_le_mul_of_nonneg_left (ratio_rise u₀)
    (show (0:ℝ) ≤ r+1 by positivity)
  rw [junction_ratio hr,junction_ratio (by omega : 2 ≤ r+1), Nat.cast_succ]
  linarith only [d,ratio_low (by omega : 0 < r+1)]

theorem junction_gap (hr : 0 < r) : junction r+1 < junction (r+1) := by
  rcases eq_or_lt_of_le (by omega : 1 ≤ r) with e|e
  · subst r
    rw [junction_two,junction_one]
    obtain ⟨_,q₀⟩ := root_spec (by decide : 0 < 2) (by norm_num : (0:ℝ) < 3)
    nlinarith
  linarith only [junction_step e]

theorem junction_min (hr : 0 < r) : 5 < junction r := by
  rcases eq_or_lt_of_le (by omega : 1 ≤ r) with h|h
  · subst r
    exact small_junction.1
  exact small_junction.1.trans (junction_mono (by decide) h)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
