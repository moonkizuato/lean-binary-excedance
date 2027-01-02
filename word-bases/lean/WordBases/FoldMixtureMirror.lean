module
public import WordBases.FoldMixtureLaw

/-! Reflection of the component labels yields symmetry about 27. Inside the intersection of all twenty-seven intervals the law is affine. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

theorem clip_flip (x : ℝ) : clip x+clip (62-x)=62 := by
  rcases le_or_gt x 0 with l|l
  · rw [clip_zero l,clip_full (by linarith only [l] : 62 ≤ 62-x),zero_add]
  rcases le_or_gt 62 x with h|h
  · rw [clip_full h,clip_zero (by linarith only [h] : 62-x ≤ 0),add_zero]
  rw [clip_body l.le h.le,clip_body (by linarith only [h]) (by linarith only [l])]
  ring

theorem share_flip (x : ℝ) (h : i < 27) :
    share (edge i) x+share (edge (26-i)) (54-x)=1 := by
  have a : 54-x-edge (26-i)=62-(x-edge i) := by linarith only [reflection h]
  rw [share,share,a,← add_div,clip_flip]
  norm_num

theorem mirror (x : ℝ) : law x+law (54-x)=1 := by
  have q : ∑ i ∈ range 27, (share (edge i) x+share (edge (26-i)) (54-x)) =
      ∑ _i ∈ range 27, (1:ℝ) := sum_congr rfl fun _ h => share_flip x (mem_range.mp h)
  rw [sum_add_distrib,sum_range_reflect (fun j => share (edge j) (54-x)) 27] at q
  rw [law,law,← add_div,q]
  norm_num

theorem median : law 27=1/2 := by
  have a := mirror 27
  norm_num at a
  linarith only [a]

theorem interior (l : 18 ≤ x) (r : x ≤ 36) (a : i < 27) :
    share (edge i) x = (x-edge i)/62 := by
  obtain ⟨u,v⟩ := edge_range a
  rw [share,clip_body (by linarith only [l,v]) (by linarith only [r,u])]

theorem centre (l : 18 ≤ x) (r : x ≤ 36) : law x=(x+4)/62 := by
  have d : ∑ i ∈ range 27, (share (edge i) x - share (edge i) 27) =
      ∑ _i ∈ range 27, (x-27)/62 := by
    refine sum_congr rfl fun i a => ?_
    rw [interior l r (mem_range.mp a),interior (by norm_num : (18:ℝ) ≤ 27)
      (by norm_num) (mem_range.mp a)]
    ring
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at d
  have m := median
  unfold law at m ⊢
  push_cast at d
  linarith only [m,d]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
