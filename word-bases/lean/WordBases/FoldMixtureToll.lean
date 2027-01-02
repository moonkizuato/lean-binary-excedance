module
public import WordBases.FoldMixturePrice

/-! Replacing each block cost by its first-order reciprocal leaves a summable error, controlled by a difference of consecutive reciprocals. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def scaleSum (m : ℕ) := forecast (beginCell m) 2 + forecast (endBlock m) 2

theorem toll_eq (h : 67500 ≤ m) : toll m*scaleSum m=31*(runLength m:ℝ) := by
  have a := begin_bound h
  have b := begin_before m
  have l := prediction_level (by omega : 2 ≤ beginCell m)
  have r := prediction_level (by omega : 2 ≤ endBlock m)
  rw [cast_level (by omega)] at l r
  rw [run_cast,toll,scaleSum,trend,trend]
  linarith only [l,r]

theorem scale_approx (h : 67500 ≤ m) :
    (m:ℝ)+1 ≤ scaleSum m ∧ |scaleSum m-2*(m:ℝ)| ≤ 1/1000 := by
  have a : (67500:ℝ) ≤ m := by exact_mod_cast h
  have l := edge_accuracy h
  have b := (begin_spacing h).1
  have r := (end_spacing h).1
  rw [abs_le]
  unfold scaleSum
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,l,b,r]

theorem toll_scaled (h : 67500 ≤ m) :
    |2*(m:ℝ)*toll m-31*runLength m| * ((m:ℝ)+1) ≤ 2 := by
  obtain ⟨l,r⟩ := scale_approx h
  have q := (run_range m).2
  have e : (0:ℝ) < scaleSum m := by linarith only [l,Nat.cast_nonneg (α:=ℝ) m]
  apply le_of_mul_le_mul_right _ e
  rw [mul_right_comm,← abs_of_pos e,← abs_mul,abs_of_pos e,
    show (2*(m:ℝ)*toll m-31*(runLength m:ℝ))*scaleSum m =
      (2*(m:ℝ)-scaleSum m)*(31*(runLength m:ℝ)) by rw [← toll_eq h];ring,
    abs_mul,abs_sub_comm,abs_of_nonneg (show 0 ≤ 31*(runLength m:ℝ) by positivity)]
  have u := mul_le_mul r (show 31*(runLength m:ℝ) ≤ 93 by linarith only [q])
    (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right u (show (0:ℝ) ≤ m+1 by positivity),l,e]

theorem toll_error (h : 67500 ≤ m) :
    |toll m-(31/2)*(runLength m:ℝ)/m| ≤ 1/(m:ℝ)-1/((m:ℝ)+1) := by
  have a : (67500:ℝ) ≤ m := by exact_mod_cast h
  have e : (0:ℝ) < m := by linarith only [a]
  have u := toll_scaled h
  rw [← abs_of_pos (show (0:ℝ) < m+1 by positivity),← abs_mul,abs_le] at u
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [u]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
