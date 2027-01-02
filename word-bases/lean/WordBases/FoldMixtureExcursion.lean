module
public import WordBases.FoldMixtureEndpoints

/-! The count rises at every step in the initial block. The forward and backward excursions of the residual both exceed one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem trend_mono (h : 2 ≤ i) (g : i ≤ j) : trend i ≤ trend j :=
  by
    unfold trend
    linarith only [sqrt_coordinate_mono h g]

theorem edge_accuracy (h : 67500 ≤ m) :
    (m:ℝ)-1/1000 ≤ forecast (beginCell m) 2 ∧
      forecast (endBlock m) 2 ≤ (m:ℝ)+1/1000 := by
  have e : (67500:ℝ) ≤ m := by exact_mod_cast h
  have p : (0:ℝ) < m := by linarith only [e]
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith only [e,(begin_spacing h).2]
  apply le_of_mul_le_mul_left _ p
  linarith only [e,(end_spacing h).2]

theorem trend_changes (h : 67500 ≤ m) :
    trend (endBlock m)-trend (beginCell m) < 1/100 ∧
    2 < trend (beginCell (m+1))-trend (endBlock m) := by
  have a := edge_accuracy h
  have b := (edge_accuracy (by omega : 67500 ≤ m+1)).1
  push_cast at b
  unfold trend
  constructor <;> linarith only [a,b]

theorem rise_difference (h : 67500 ≤ m) :
    targetShift (endBlock m)-targetShift (beginCell m) =
      runLength m-(trend (endBlock m)-trend (beginCell m)) := by
  rw [targetShift,targetShift,begin_value h,end_value h,full_next h,Nat.cast_add]
  ring

theorem fall_difference (h : 67500 ≤ m) :
    targetShift (endBlock m)-targetShift (beginCell (m+1)) =
      trend (beginCell (m+1))-trend (endBlock m) := by
  rw [targetShift,targetShift,begin_value (by omega : 67500 ≤ m+1),end_value h]
  ring

theorem excursions (h : 67500 ≤ m) :
    1 < targetShift (endBlock m)-targetShift (beginCell m) ∧
    1 < targetShift (endBlock m)-targetShift (beginCell (m+1)) := by
  rw [rise_difference h,fall_difference h]
  constructor <;> linarith only [trend_changes h,(run_range m).1]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
