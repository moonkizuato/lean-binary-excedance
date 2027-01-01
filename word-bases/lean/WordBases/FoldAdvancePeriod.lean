module
public import WordBases.FoldAdvanceCount

/-! Twenty-seven successive cells contain exactly sixty-two exceptional lengths. The table records the counts before each residue. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def subtotal (m : ℕ) : ℕ :=
  ([0,2,4,7,9,11,14,16,18,20,22,25,28,30,32,34,36,39,42,44,46,48,50,53,55,57,60][m%27]?).getD 0

theorem period_table : ∀ i : Fin 27,
    62*((i.val+1)/27)+subtotal (i.val+1) = subtotal i.val+runLength i.val ∧
    62*i.val ≤ 27*subtotal i.val+26 ∧ 27*subtotal i.val ≤ 62*i.val+18 := by
  decide

theorem mod4 (m : ℕ) : 4*(m%27)^2%27=4*m^2%27 := by
  simp only [Nat.mul_mod,Nat.pow_mod,Nat.mod_mod]

theorem run_residue (m : ℕ) : runLength (m%27)=runLength m := by
  have t := mod4 m
  unfold runLength endBlock beginCell
  omega

theorem period_step (m : ℕ) :
    62*((m+1)/27)+subtotal (m+1)=62*(m/27)+subtotal m+runLength m := by
  have d := (period_table ⟨m%27,by omega⟩).1
  change 62*((m%27+1)/27)+subtotal (m%27+1)=subtotal (m%27)+runLength (m%27) at d
  rw [run_residue] at d
  unfold subtotal at d ⊢
  rw [Nat.mod_mod,show (m%27+1)%27=(m+1)%27 by omega] at d
  omega

theorem residue_bounds (m : ℕ) :
    62*(m%27) ≤ 27*subtotal m+26 ∧ 27*subtotal m ≤ 62*(m%27)+18 := by
  have d := (period_table ⟨m%27,by omega⟩).2
  simpa only [subtotal,Nat.mod_mod] using d

theorem full_formula (h : 67500 ≤ m) :
    fullCount m+155000=62*(m/27)+subtotal m := by
  induction m,h using Nat.le_induction with
  | base =>
    rw [fullCount,Ico_self,sum_empty]
    decide
  | succ m h ih =>
    have d : fullCount (m+1)=fullCount m+runLength m := sum_Ico_succ_top h _
    have a := period_step m
    omega

theorem full_next (h : 67500 ≤ m) : fullCount (m+1)=fullCount m+runLength m :=
  sum_Ico_succ_top h _

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
