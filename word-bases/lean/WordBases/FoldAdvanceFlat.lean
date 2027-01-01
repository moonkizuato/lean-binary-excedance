module
public import WordBases.FoldAdvanceFluctuation

/-! Exact values of the count on the long intervals between successive short runs. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem begin_value (e : 67500 ≤ m) : count3 (beginCell m)=fullCount m := by
  have h := begin_bound e
  have t := tick_min h
  have s : level (beginCell m) ≤ 4*m^2 := by unfold level beginCell; omega
  have g := (second_cell _ _).mp (rfl : tick (beginCell m) 2=tick (beginCell m) 2)
  have a : tick (beginCell m) 2 ≤ m := by
    by_contra! bad
    have := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
    omega
  rw [evaluate,count_chunks h]
  rcases eq_or_lt_of_le a with v|v
  · rw [v,partialCount]
    omega
  have p : tick (beginCell m) 2+1=m := by
    by_contra! bad
    have d := far_apart (show 67500 ≤ tick (beginCell m) 2+1 by omega)
    have u := Nat.pow_le_pow_left (show tick (beginCell m) 2+1+1 ≤ m by omega) 2
    have q : 4*m^2 < level (beginCell m)+27 := by unfold level beginCell;omega
    omega
  have x : endBlock (tick (beginCell m) 2) ≤ beginCell m := by
    have u := block_end t
    rw [p] at u
    exact u.le
  rw [partialCount,min_eq_right x]
  exact (full_next t).symm.trans (congrArg fullCount p)

theorem end_value (e : 67500 ≤ m) : count3 (endBlock m)=fullCount (m+1) := by
  have g : shortBlock m (endBlock m) := by
    have h := (lengths_23 m).1
    unfold runLength at h
    exact block_iff.mpr ⟨by omega,le_rfl⟩
  rw [count_in_block e g,full_next e,runLength]

theorem flat (e : 67500 ≤ m) (a : endBlock m ≤ n) (b : n ≤ beginCell (m+1)) :
    count3 n=fullCount (m+1) := by
  have u := count3_mono a
  have v := count3_mono b
  rw [end_value e] at u
  rw [begin_value (by omega : 67500 ≤ m+1)] at v
  exact le_antisymm v u

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
