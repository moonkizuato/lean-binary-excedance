module
public import WordBases.FoldAdvanceSampling

/-! Any prescribed value in a residue interval can be approximated with an explicit error of order one over the cell label. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem place_distance (h : 67500 ≤ m) (l : (m:ℝ) ≤ y) :
    (m:ℝ)*|forecast (place m y) 2-y| ≤ 17 := by
  have hn : 2 ≤ place m y := by have := (place_floor h y).2;omega
  have p := forecast_pos hn (by decide : 0 < 2)
  have v : 0 < forecast (place m y) 2+y := by
    linarith only [p,l,Nat.cast_nonneg (α:=ℝ) m]
  have d := place_level l
  rw [prediction_level hn,← mul_sub,sq_sub_sq,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos v] at d
  have t := mul_le_mul_of_nonneg_right
    (by linarith only [p,l] : (m:ℝ) ≤ forecast (place m y) 2+y)
    (abs_nonneg (forecast (place m y) 2-y))
  linarith only [t,d]

theorem within_cell (h : 67500 ≤ m) (a : residual3 (m+1) ≤ x)
    (b : x ≤ residual3 (m+1)+62) :
    ∃ n : ℕ, m ≤ n ∧ 675000001 ≤ n ∧ (m:ℝ)*|discrepancy n-x| ≤ 1054 := by
  let y := (m:ℝ)+1+(residual3 (m+1)-x)/62
  have l : (m:ℝ) ≤ y := by unfold y;linarith only [b]
  have u : y ≤ (m:ℝ)+1 := by unfold y;linarith only [a]
  refine ⟨place m y,(place_floor h y).1,(place_floor h y).2,?_⟩
  have d : discrepancy (place m y)-x= -62*(forecast (place m y) 2-y) := by
    rw [discrepancy,place_count h l u]
    unfold y
    rw [residual3,Nat.cast_succ]
    ring
  rw [d,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 62)]
  linarith only [place_distance h l]

theorem lower_residue (h : 67500 ≤ m) (d : m%27=9) : residual3 (m+1)= -26 := by
  rw [residue3 (by omega : 67500 ≤ m+1),subtotal,show (m+1)%27=10 by omega]
  norm_num

theorem upper_residue (h : 67500 ≤ m) (d : m%27=17) : residual3 (m+1)=18 := by
  rw [residue3 (by omega : 67500 ≤ m+1),subtotal,show (m+1)%27=18 by omega]
  norm_num

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
