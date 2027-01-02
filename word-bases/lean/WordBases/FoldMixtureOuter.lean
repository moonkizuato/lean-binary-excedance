module
public import WordBases.FoldMixtureSlice

/-! The two outer intervals overlap on a segment of length eighteen. Their joint contribution to a window is at most forty-five. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

theorem pair_upper (x : ℝ) :
    spanMass (-26) x+spanMass 18 x ≤ 45 := by
  rcases le_or_gt x (-9) with a|a
  · have b : spanMass 18 x = 0 := by
      rw [spanMass,clip_zero (by linarith only [a]),clip_zero (by linarith only [a]),sub_zero]
    linarith only [b,span_upper (-26) x]
  rcases le_or_gt 36 x with b|b
  · have c : spanMass (-26) x = 0 := by
      rw [spanMass,clip_full (by linarith only [b]),clip_full (by linarith only [b]),sub_self]
    linarith only [c,span_upper 18 x]
  have c : clip (x+27-18) ≤ x+27-18 :=
    max_le (by linarith only [a]) (min_le_right ..)
  have d : x-(-26) ≤ clip (x-(-26)) :=
    le_max_of_le_right (le_min (by linarith only [b]) le_rfl)
  unfold spanMass
  linarith only [c,d,(clip_mem (x+27-(-26))).2,(clip_mem (x-18)).1]

theorem pair_equal (a : 12 ≤ x) (b : x ≤ 15) :
    spanMass (-26) x+spanMass 18 x = 45 := by
  rw [spanMass,spanMass,clip_full (by linarith only [a] : 62 ≤ x+27-(-26)),
    clip_body (by linarith only [a] : 0 ≤ x-(-26)) (by linarith only [b]),
    clip_body (by linarith only [a] : 0 ≤ x+27-18) (by linarith only [b]),
    clip_zero (by linarith only [b] : x-18 ≤ 0)]
  ring

def middle := ((range 27).erase 9).erase 17

theorem mem_middle : i ∈ middle ↔ i < 27 ∧ i ≠ 9 ∧ i ≠ 17 := by
  rw [middle,mem_erase,mem_erase,mem_range]
  tauto

theorem split_window (x : ℝ) :
    1674*window x = (∑ i ∈ middle, spanMass (edge i) x) +
      spanMass (-26) x + spanMass 18 x := by
  let f (i : ℕ) := spanMass (edge i) x
  have a := sum_erase_add (range 27) f (by decide : 9 ∈ range 27)
  have b := sum_erase_add ((range 27).erase 9) f (by decide : 17 ∈ (range 27).erase 9)
  rw [window_sum,← outside_edges.1,← outside_edges.2.1,middle]
  unfold f at a b
  linarith only [a,b]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
