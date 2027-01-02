module
public import WordBases.FoldMixtureResidues

/-! The candidate probability law is a uniform mixture of the twenty-seven shifted intervals. It has a global Lipschitz bound. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

def law (x : ℝ) := (∑ i ∈ range 27, share (edge i) x)/27

theorem law_mem (x : ℝ) : 0 ≤ law x ∧ law x ≤ 1 := by
  have h : ∑ i ∈ range 27, share (edge i) x ≤ ∑ _i ∈ range 27, (1:ℝ) :=
    sum_le_sum fun _ _ => (share_mem _ _).2
  norm_num at h
  exact ⟨div_nonneg (sum_nonneg fun _ _ => (share_mem _ _).1) (by norm_num),
    (div_le_one (by norm_num : (0:ℝ)<27)).mpr h⟩

theorem law_mono (h : x ≤ y) : law x ≤ law y :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => share_mono _ h) (by norm_num)

theorem law_dist (h : x ≤ y) : law y-law x ≤ (y-x)/62 := by
  have g : ∑ i ∈ range 27, (share (edge i) y-share (edge i) x) ≤
      ∑ _i ∈ range 27, (y-x)/62 := sum_le_sum fun _ _ => share_dist _ h
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at g
  push_cast at g
  unfold law
  linarith only [g]

theorem law_zero (h : x ≤ -26) : law x = 0 := by
  have c (i : ℕ) (u : i ∈ range 27) : share (edge i) x = 0 := by
    rw [share,clip_zero (sub_nonpos.mpr (h.trans (edge_range (mem_range.mp u)).1)),zero_div]
  rw [law,sum_eq_zero c,zero_div]

theorem law_one (h : 80 ≤ x) : law x = 1 := by
  have c (i : ℕ) (u : i ∈ range 27) : share (edge i) x = 1 := by
    have a := (edge_range (mem_range.mp u)).2
    rw [share,clip_full (by linarith only [h,a] : 62 ≤ x-edge i)]
    norm_num
  rw [law,sum_congr rfl c]
  norm_num

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
