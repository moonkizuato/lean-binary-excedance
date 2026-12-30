module
public import WordBases.FoldPeakRowStarts
public import WordBases.FoldPeakBudget

/-! Symmetry, short splits and stretches with only one available endpoint. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem flip (z : ℝ) (i a b : ℕ) (v : List ℕ) :
    flow z i b a v = flow z i a b v := by
  induction v generalizing i a b with
  | nil => simp [flow_nil,and_comm]
  | cons w v ih =>
    rw [flow_cons,flow_cons,← sum_range_reflect]
    refine sum_congr rfl (fun p hp => ?_)
    have := mem_range.mp hp
    rw [show w+1-1-p=w-p by omega,show w-(w-p)=p by omega,ih]
    simp only [exitWeight,and_comm,add_comm]

theorem side (z : ℝ) (i a b w : ℕ) (v : List ℕ) :
    piece z i a b v 0 w = piece z i b a v w 0 := by
  rw [piece,piece,flip z (i+1) (b+w)]
  simp only [exitWeight,and_comm,add_comm]

theorem thin (z : ℝ) (v : List ℕ) (pos : 0 < w) (e : w ≤ (i-a)+(i-b)+1) :
    flow z i a b (w::v) = piece z i a b v w 0 + piece z i b a v w 0 := by
  rw [endpoints z _ _ _ _ pos,side,sum_eq_zero,add_zero,add_comm]
  intro p hp
  apply invalid
  have := mem_range.mp hp
  unfold fits
  omega

theorem forced (z : ℝ) (a w : ℕ) (v : List ℕ) (e : i < b) :
    flow z i a b (w::v) = piece z i a b v w 0 := by
  rw [flow_cons,sum_eq_single_of_mem w (mem_range.mpr (by omega)),Nat.sub_self]
  · rfl
  intro x hx ne
  have := mem_range.mp hx
  exact invalid z v (by unfold fits;omega)

theorem last (z : ℝ) (w : ℕ) (ha : a ≤ i) (hb : b ≤ i) :
    flow z i a b [w] = if w=(i-a)+(i-b)+2 then z^2 else 0 := by
  split
  · next e => exact at_last z ha hb (by omega)
  apply flow_invalid
  simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
