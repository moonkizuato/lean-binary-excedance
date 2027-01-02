module
public import WordBases.FoldMixtureMirror

/-! A lower bound on every interval in the support complements the Lipschitz estimate. In particular the median is unique. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

theorem component (h : i < 27) (l : edge i ≤ x) (b : x ≤ y) (u : y ≤ edge i+62) :
    y-x ≤ 1674*(law y-law x) := by
  have g : share (edge i) y-share (edge i) x ≤
      ∑ k ∈ range 27, (share (edge k) y-share (edge k) x) :=
    single_le_sum (f:=fun k => share (edge k) y-share (edge k) x)
      (fun _ _ => sub_nonneg.mpr (share_mono _ b)) (mem_range.mpr h)
  rw [sum_sub_distrib,share,share,clip_body (by linarith only [l,b]) (by linarith only [u]),
    clip_body (by linarith only [l]) (by linarith only [b,u])] at g
  unfold law
  linarith only [g]

theorem lower_slope (l : -26 ≤ x) (b : x ≤ y) (u : y ≤ 80) :
    y-x ≤ 1674*(law y-law x) := by
  obtain ⟨p,q,_⟩ := outside_edges
  rcases le_or_gt y 27 with h|h
  · exact component (by decide : 9 < 27) (by linarith only [l,p]) b (by linarith only [p,h])
  rcases le_or_gt 27 x with a|a
  · exact component (by decide : 17 < 27) (by linarith only [q,a]) b (by linarith only [q,u])
  have c := component (by decide : 9 < 27) (by linarith only [l,p] : edge 9 ≤ x)
    a.le (by linarith only [p])
  have d := component (by decide : 17 < 27) (by linarith only [q] : edge 17 ≤ 27)
    h.le (by linarith only [q,u])
  linarith only [c,d]

theorem strictly_increases (l : -26 ≤ x) (b : x < y) (u : y ≤ 80) :
    law x < law y := by linarith only [b,lower_slope l b.le u]

theorem median_iff (x : ℝ) : law x=1/2 ↔ x=27 := by
  refine ⟨fun h => ?_,fun g => g.symm ▸ median⟩
  have a : -26 ≤ x := le_of_not_gt fun q => by linarith only [law_zero q.le,h]
  have b : x ≤ 80 := le_of_not_gt fun q => by linarith only [law_one q.le,h]
  rcases le_total x 27 with d|d
  · linarith only [lower_slope a d (by norm_num),h,median,d]
  linarith only [lower_slope (by norm_num) d b,h,median,d]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
