module
public import WordBases.FoldAdvanceTheorem

/-! The distribution function of a uniform interval of length sixty-two. We use strict inequalities for the empirical counts. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

def clip (x : ℝ) := max 0 (min 62 x)

def share (e x : ℝ) := clip (x-e)/62

theorem clip_mem (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 62 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

theorem clip_zero (h : x ≤ 0) : clip x = 0 :=
  max_eq_left ((min_le_right ..).trans h)

theorem clip_body (h : 0 ≤ x) (u : x ≤ 62) : clip x = x := by
  rw [clip,min_eq_right u,max_eq_right h]

theorem clip_full (h : 62 ≤ x) : clip x = 62 := by
  rw [clip,min_eq_left h,max_eq_right (by norm_num)]

theorem clip_mono (h : x ≤ y) : clip x ≤ clip y :=
  max_le_max le_rfl (min_le_min le_rfl h)

theorem clip_dist (h : x ≤ y) : clip y-clip x ≤ y-x := by
  rcases le_or_gt y 0 with a|a
  · rw [clip_zero a,clip_zero (h.trans a)]
    linarith only [h]
  rcases le_or_gt 62 x with b|b
  · rw [clip_full b,clip_full (b.trans h)]
    linarith only [h]
  have u : clip y ≤ y := max_le a.le (min_le_right ..)
  have v : x ≤ clip x := le_max_of_le_right (le_min b.le le_rfl)
  linarith only [u,v]

theorem share_mem (e x : ℝ) : 0 ≤ share e x ∧ share e x ≤ 1 := by
  have := clip_mem (x-e)
  unfold share
  constructor <;> linarith only [this]

theorem share_mono (e : ℝ) (h : x ≤ y) : share e x ≤ share e y :=
  div_le_div_of_nonneg_right (clip_mono (sub_le_sub_right h _)) (by norm_num)

theorem share_dist (e : ℝ) (h : x ≤ y) : share e y-share e x ≤ (y-x)/62 := by
  unfold share
  linarith only [clip_dist (sub_le_sub_right h e)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
