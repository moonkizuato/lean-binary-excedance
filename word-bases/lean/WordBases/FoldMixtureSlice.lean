module
public import WordBases.FoldMixtureSlope

/-! The mass assigned to an interval of length 27 reduces to lengths clipped at the two ends of each component. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

def spanMass (e x : ℝ) := clip (x+27-e)-clip (x-e)

def window (x : ℝ) := law (x+27)-law x

theorem span_upper (e x : ℝ) : spanMass e x ≤ 27 := by
  unfold spanMass
  linarith only [clip_dist (by linarith : x-e ≤ x+27-e)]

theorem span_full (a : e ≤ x) (b : x+27 ≤ e+62) : spanMass e x = 27 := by
  rw [spanMass,clip_body (by linarith only [a]) (by linarith only [b]),
    clip_body (by linarith only [a]) (by linarith only [b])]
  ring

theorem span_left (a : x < e) : spanMass e x < 27 := by
  have h : clip (x+27-e) < 27 := max_lt (by norm_num) ((min_le_right ..).trans_lt
    (by linarith only [a] : x+27-e < 27))
  rwa [spanMass,clip_zero (sub_nonpos.mpr a.le),sub_zero]

theorem span_right (a : e+62 < x+27) : spanMass e x < 27 := by
  have h : 35 < clip (x-e) := lt_of_lt_of_le
    (lt_min (by norm_num) (by linarith only [a] : 35 < x-e)) (le_max_right ..)
  rw [spanMass,clip_full (by linarith only [a])]
  linarith only [h]

theorem span_iff (e x : ℝ) : spanMass e x = 27 ↔ e ≤ x ∧ x+27 ≤ e+62 :=
  ⟨fun h => ⟨le_of_not_gt fun a => (span_left a).ne h,
    le_of_not_gt fun a => (span_right a).ne h⟩,fun a => span_full a.1 a.2⟩

theorem window_sum (x : ℝ) :
    1674*window x = ∑ i ∈ range 27, spanMass (edge i) x := by
  have h : ∑ i ∈ range 27, spanMass (edge i) x =
      ∑ i ∈ range 27, 62*(share (edge i) (x+27)-share (edge i) x) := by
    refine sum_congr rfl (fun i _ => ?_)
    unfold spanMass share
    ring
  rw [h,← mul_sum,sum_sub_distrib,window,law,law]
  ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
