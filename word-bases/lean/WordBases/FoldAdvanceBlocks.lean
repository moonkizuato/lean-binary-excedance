module
public import WordBases.FoldAdvanceThird

/-! The lengths with three grid points occur in disjoint runs of two or three consecutive integers. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def beginCell (m : ℕ) := 4*m^2/27+1
def endBlock (m : ℕ) := (4*m^2+65)/27+1
def runLength (m : ℕ) := endBlock m-beginCell m

theorem block_iff : shortBlock m n ↔ beginCell m < n ∧ n ≤ endBlock m := by
  unfold shortBlock level beginCell endBlock
  omega

theorem lengths_23 (m : ℕ) : 2 ≤ runLength m ∧ runLength m ≤ 3 := by
  unfold runLength endBlock beginCell
  omega

theorem begin_bound (h : 67500 ≤ m) : 675000001 ≤ beginCell m := by
  have t := Nat.pow_le_pow_left h 2
  unfold beginCell
  omega

theorem block_end (h : 67500 ≤ m) : endBlock m < beginCell (m+1) := by
  have g : 4*m^2+65+27 ≤ 4*(m+1)^2 := by linarith only [h]
  unfold endBlock beginCell
  omega

theorem cell_below (p : 67500 ≤ m) (g : m < tick n 2) :
    endBlock m ≤ n := by
  have a := (tick_second n (m+1)).mp g
  have b := far_apart p
  unfold level at a
  unfold endBlock
  omega

theorem next_in_block (h : 67500 ≤ m) (a : 0 < j) (b : j ≤ runLength m) :
    675000001 ≤ beginCell m+j ∧ tick (beginCell m+j) 2=m ∧
      (betweenSet (beginCell m+j) 2).ncard=3 := by
  have u := begin_bound h
  have t : shortBlock m (beginCell m+j) := by
    rw [block_iff]
    unfold runLength at b
    omega
  exact ⟨by omega,unique_label h t,(three_iff (by omega)).mpr ⟨m,h,t⟩⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
