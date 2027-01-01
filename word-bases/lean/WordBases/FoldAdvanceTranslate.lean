module
public import WordBases.FoldAdvanceLocation

/-! An exact completed square converts the bound at the shifted argument into a signed estimate at the original weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem ratio_lower (hn : 2 ≤ n) (hy : 0 < y)
    (hx : 6 ≤ scaled n z) (b : scaled n z-scaled n y < 1/2) :
    9/10*z < y := by
  by_contra! bad
  have q : (2:ℝ) ≤ n := by exact_mod_cast hn
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le bad 2)
    (show 0 ≤ (n:ℝ)-1 by linarith only [q])
  unfold scaled at hx b
  linarith only [a,hx,b]

theorem translate_identity (n : ℕ) (z y : ℝ) :
    (((n:ℝ)-1)*(z+y)+2)*(((n:ℝ)-1)*(y-z)-2) =
      ((n:ℝ)-1)*(scaled n y-shifted n z)-4 := by
  unfold shifted scaled
  ring

theorem translate (hn : 2 ≤ n) (hz : 0 < z) (hy : 0 < y) (hx : 6 ≤ scaled n z)
    (b : scaled n z-scaled n y < 1/2) (hr : 2 ≤ r)
    (a : |shifted n z-scaled n y| ≤ width r*z^2) :
    |((n:ℝ)-1)*(y-z)-2| < 8*((r:ℝ)+2)^2*z := by
  have q : (2:ℝ) ≤ n := by exact_mod_cast hn
  have t : 0 < (n:ℝ)-1 := by linarith only [q]
  have p := ratio_lower hn hy hx b
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  have g := pow_le_pow_left₀ (by norm_num) (show (4:ℝ) ≤ r+2 by linarith only [h]) 2
  have d := mul_le_mul g hx (by norm_num) (by positivity)
  have m : 0 < ((n:ℝ)-1)*(z+y)+2 := by positivity
  apply lt_of_mul_lt_mul_left _ m.le
  conv_lhs => lhs; rw [← abs_of_pos m]
  rw [← abs_mul,translate_identity]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_of_pos t,abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have s := mul_le_mul_of_nonneg_left a t.le
  unfold width at s
  unfold scaled at d
  have j := mul_lt_mul_of_pos_left p
    (show 0 < ((r:ℝ)+2)^2*z*((n:ℝ)-1) by positivity)
  linarith only [s,d,j,show 0 ≤ ((r:ℝ)+2)^2*z by positivity]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
