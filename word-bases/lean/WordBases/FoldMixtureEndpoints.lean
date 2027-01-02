module
public import WordBases.FoldMixtureTrack

/-! The square-root coordinate at either end of a short block is within seventeen divided by the cell index of the integer index. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem begin_before (m : ℕ) : beginCell m < endBlock m := by
  have e := (lengths_23 m).1
  unfold runLength at e
  omega

theorem run_cast (m : ℕ) : (runLength m:ℝ)=(endBlock m:ℝ)-beginCell m :=
  Nat.cast_sub (begin_before m).le

theorem run_range (m : ℕ) : (2:ℝ) ≤ runLength m ∧ (runLength m:ℝ) ≤ 3 := by
  exact_mod_cast lengths_23 m

theorem endpoint_squares (h : 67500 ≤ m) :
    4*(m:ℝ)^2-27 < 4*(forecast (beginCell m) 2)^2 ∧
    4*(forecast (beginCell m) 2)^2 ≤ 4*(m:ℝ)^2 ∧
    4*(m:ℝ)^2 < 4*(forecast (endBlock m) 2)^2 ∧
    4*(forecast (endBlock m) 2)^2 ≤ 4*(m:ℝ)^2+65 := by
  have l := begin_bound h
  have r := begin_before m
  have u : 4*(m:ℝ)^2 < (level (beginCell m):ℝ)+27 := by
    exact_mod_cast (show 4*m^2 < level (beginCell m)+27 by unfold level beginCell;omega)
  rw [← prediction_level (by omega : 2 ≤ beginCell m),← prediction_level (by omega : 2 ≤ endBlock m)]
  refine ⟨by linarith only [u],?_,?_,?_⟩
  · exact_mod_cast (show level (beginCell m) ≤ 4*m^2 by unfold level beginCell;omega)
  · exact_mod_cast (show 4*m^2 < level (endBlock m) by unfold level endBlock;omega)
  exact_mod_cast (show level (endBlock m) ≤ 4*m^2+65 by unfold level endBlock;omega)

theorem begin_spacing (h : 67500 ≤ m) :
    0 ≤ (m:ℝ)-forecast (beginCell m) 2 ∧
    (m:ℝ)*((m:ℝ)-forecast (beginCell m) 2) ≤ 7 := by
  have b := begin_bound h
  have l := forecast_pos (by omega : 2 ≤ beginCell m) (by decide : 0 < 2)
  have u := (endpoint_squares h).1
  have r : (0:ℝ) ≤ m-forecast (beginCell m) 2 := sub_nonneg.mpr
    (le_of_not_gt (mt ((begin_lt (by omega : 2 ≤ beginCell m)).mpr) (lt_irrefl _)))
  exact ⟨r,by linarith only [u,mul_nonneg l.le r]⟩

theorem end_spacing (h : 67500 ≤ m) :
    0 ≤ forecast (endBlock m) 2-(m:ℝ) ∧
    (m:ℝ)*(forecast (endBlock m) 2-(m:ℝ)) ≤ 17 := by
  have b := begin_bound h
  have p := begin_before m
  have l := forecast_pos (by omega : 2 ≤ endBlock m) (by decide : 0 < 2)
  have u := (endpoint_squares h).2.2.2
  have r := ((begin_lt (by omega : 2 ≤ endBlock m)).mp p).le
  exact ⟨sub_nonneg.mpr r,by linarith only [u,mul_nonneg l.le (sub_nonneg.mpr r)]⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
