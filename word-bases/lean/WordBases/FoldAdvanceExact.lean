module
public import WordBases.FoldAdvancePeriod

/-! Count all three-point exceptions with one integer square root and a fixed residue table. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def count3 (n : ℕ) : ℕ :=
  if 675000001 ≤ n then
    let m := tick n 2
    62*(m/27-2500)+subtotal m+partialCount n m
  else 0

theorem evaluate (n : ℕ) : count3 n = #(triples n) := by
  unfold count3
  split
  next h =>
    rw [count_chunks h]
    have g := tick_min h
    have t := full_formula g
    dsimp only
    omega
  next h =>
    have t : triples n=∅ := by
      ext i
      simp only [triples,mem_filter,mem_Icc,notMem_empty,iff_false]
      rintro ⟨⟨a,b⟩,_⟩
      omega
    rw [t,card_empty]

theorem exact_count (n : ℕ) :
    ((Icc 675000001 n).filter (fun i => (betweenSet i 2).ncard=3)).card=count3 n :=
  (evaluate n).symm

theorem count_range (e : 675000001 ≤ n) (g : tick n 2=m) :
    fullCount m ≤ count3 n ∧ count3 n ≤ fullCount (m+1) := by
  have u := tick_min e
  rw [evaluate,count_chunks e,g,full_next (by omega : 67500 ≤ m)]
  unfold partialCount runLength
  omega

theorem count_in_block (h : 67500 ≤ m) (g : shortBlock m n) :
    count3 n=fullCount m+(n-beginCell m) := by
  have a := (begin_bound h).trans (block_iff.mp g).1.le
  rw [evaluate,count_chunks a,unique_label h g,partialCount,min_eq_left (block_iff.mp g).2]

theorem count_at_offset (h : 67500 ≤ m) (a : 0 < j) (b : j ≤ runLength m) :
    count3 (beginCell m+j)=fullCount m+j := by
  have g : shortBlock m (beginCell m+j) := by
    rw [block_iff]
    unfold runLength at b
    omega
  rw [count_in_block h g]
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
