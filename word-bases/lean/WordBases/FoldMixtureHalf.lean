module
public import WordBases.FoldMixtureBias

/-! Integer evaluation at half-integers. Two small exact sums determine all five probabilities by reflection. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def twiceArea (k : ℤ) : ℤ :=
  ∑ i ∈ range 27, max 0 (min 124 (k-2*offset i))

theorem twice_clip (x : ℝ) : 2*clip x=max 0 (min 124 (2*x)) := by
  rw [clip,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem twice_share (k : ℤ) (i : ℕ) :
    124*share (edge i) (k/2) = (↑(max 0 (min 124 (k-2*offset i))):ℝ) := by
  rw [Int.cast_max,Int.cast_min,Int.cast_sub,Int.cast_mul,Int.cast_zero,Int.cast_ofNat,
    Int.cast_ofNat,share,edge]
  have g := twice_clip ((k:ℝ)/2-offset i)
  rw [show 2*((k:ℝ)/2-offset i)=(k:ℝ)-2*offset i by ring] at g
  linarith only [g]

theorem at_half (k : ℤ) : 3348*law (k/2)=twiceArea k := by
  have g := sum_congr (s₁:=range 27) rfl (fun i _ => twice_share k i)
  rw [← mul_sum] at g
  rw [twiceArea,Int.cast_sum,← g,law]
  ring

set_option maxRecDepth 4096 in
theorem two_values : twiceArea (-27)=53 ∧ twiceArea 27=954 := by decide

theorem lower_values : law (-27/2)=53/3348 ∧ law (27/2)=954/3348 := by
  have l := at_half (-27)
  have r := at_half 27
  rw [two_values.1] at l
  rw [two_values.2] at r
  push_cast at l r
  constructor <;> linarith only [l,r]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
