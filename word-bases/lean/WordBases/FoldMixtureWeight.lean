module
public import WordBases.FoldMixtureTail

/-! All twenty-seven cells of cycle j can be weighted by the same number 8j+4. The remaining per-cell error is at most seven. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

theorem floor_error (m : ℕ) (y : ℝ) :
    |((beginCell (m+1):ℝ)-boundary y) - (4*((m:ℝ)+1)^2-4*y^2)/27| ≤ 1 := by
  have a := floor_pair ((m:ℝ)+1)
  have b := floor_pair y
  rw [← boundary_nat,Nat.cast_add,Nat.cast_one,abs_le]
  constructor <;> linarith only [a,b]

theorem weight_error (u : i < 27) (l : 0 ≤ p) (b : p ≤ 1) (j : ℕ) :
    |(4*(27*(j:ℝ)+i+1)^2-4*(27*(j:ℝ)+i+1-p)^2)/27-(8*j+4)*p| ≤ 4 := by
  have v : (i:ℝ) ≤ 26 := by exact_mod_cast (by omega : i ≤ 26)
  have h : 0 ≤ 8*(i:ℝ)+8-4*p := by linarith only [Nat.cast_nonneg (α:=ℝ) i,b]
  have a : 8*(i:ℝ)+8-4*p ≤ 216 := by linarith only [v,l]
  rw [abs_le]
  constructor
  · linarith only [mul_nonneg h l,b]
  linarith only [mul_le_mul_of_nonneg_right a l,b]

theorem one_cell (h : 2500 ≤ j) (u : i < 27) (x : ℝ) :
    |tally (beginCell (27*j+i)) (beginCell (27*j+i+1)) x-
      (8*(j:ℝ)+4)*share (edge i) x| ≤ 7 := by
  have hm : 67500 ≤ 27*j+i := by omega
  have a := abs_le.mp (cell_count hm x)
  have b := abs_le.mp (floor_error (27*j+i) (point (27*j+i) x))
  have c := share_mem (edge i) x
  have d := abs_le.mp (weight_error u c.1 c.2 j)
  unfold point at a b
  rw [change_label h i] at a b
  push_cast at a b
  rw [abs_le]
  constructor <;> linarith only [a,b,d]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
