module
public import WordBases.FoldShiftedEndpoint

/-! One error bound covers the first and all subsequent switches. The translation is in the scaled length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def slope (r : ℕ) := if r=1 then initial else (4:ℝ)

def control (B r : ℕ) := if r=1 then (4:ℝ) else laterCost B r

theorem slope_bounds (r : ℕ) : 4 ≤ slope r ∧ slope r < 7 := by
  unfold slope
  split
  · exact ⟨by linarith only [initial_bounds.1],initial_bounds.2⟩
  constructor <;> norm_num

theorem slope_pos (r : ℕ) : 0 < slope r := by linarith only [(slope_bounds r).1]

theorem control_pos (B r : ℕ) : 0 < control B r := by
  unfold control
  split
  · norm_num
  exact laterCost_pos ..

theorem displaced (s : Switch n r z) (h : Fine B n z) (low : z ≤ 1/32)
    (hn : 3 ≤ n) (hr : 0 < r) :
    |scaled n z+slope r*z-junction r| ≤ control B r*z^2 := by
  unfold slope control
  split
  · subst r
    obtain ⟨a,b⟩ := endpoint_shift s low hn
    exact abs_le.mpr ⟨by linarith only [a,sq_nonneg z],b.le⟩
  exact shifted_later h low hn (by omega) s

theorem scaled_size (h : Regime B n z) : scaled n z ≤ B := by
  unfold scaled
  linarith only [h.size,sq_nonneg z]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
