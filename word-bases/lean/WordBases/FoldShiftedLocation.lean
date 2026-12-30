module
public import WordBases.FoldShiftedBounds

/-! A common displacement for switches between power branches. Both comparisons use the same maximum. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def laterCost (B r : ℕ) := factor r * (error B r+error B (r+1))

theorem laterCost_pos (B r : ℕ) : 0 < laterCost B r :=
  mul_pos (factor_pos r) (add_pos (error_pos ..) (error_pos ..))

theorem shifted_later (h : Fine B n z) (low : z ≤ 1/32) (hn : 3 ≤ n)
    (hr : 2 ≤ r) (s : Switch n r z) :
    |scaled n z+4*z-junction r| ≤ laterCost B r*z^2 := by
  have x : 1 ≤ scaled n z+4*z := by
    have a : (2:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [h.pos,a,peak_above_two h.toSmall (by omega) hr s.left]
  obtain ⟨a,b⟩ := abs_le.mp (corrected h low hn hr s.left)
  obtain ⟨c,d⟩ := abs_le.mp (corrected h low hn (by omega) s.right)
  rw [laterCost,mul_assoc]
  apply (separation (by omega : 0 < r) x).trans
  apply mul_le_mul_of_nonneg_left _ (factor_pos r).le
  exact abs_le.mpr ⟨by linarith only [a,d],by linarith only [b,c]⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
