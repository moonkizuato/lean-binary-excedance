module
public import WordBases.FoldSpaceCriterion

/-! The field of rational numbers satisfies the unboundedness hypothesis without any imported limits. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset


theorem rationals (x : ℚ) : ∃ n : ℕ, x<n := by
  refine ⟨(x.floor+1).natAbs, (Rat.lt_floor_add_one x).trans_le ?_⟩
  have h := Int.cast_le (R:=ℚ) |>.mpr (Int.le_natAbs (a:=x.floor+1))
  rwa [Int.cast_natCast] at h

theorem rational_test {z B : ℚ} (hz : 0<z) (hb : 0<B) :
    Dominates z B ↔ Tests z B := exact_bound rationals hz hb

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
