module
public import WordBases.FoldAdvanceExact

/-! Invert the count on positive ranks. A table of 62 entries returns the cell within each period of 27 labels. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def offset3 (t : ℕ) : ℕ :=
  ([0,0,1,1,2,2,2,3,3,4,4,5,5,5,6,6,7,7,8,8,9,9,10,10,10,11,11,11,12,12,13,13,14,14,15,15,16,16,16,17,17,17,18,18,19,19,20,20,21,21,22,22,22,23,23,24,24,25,25,25,26,26][t]?).getD 0

def label3 (j : ℕ) := 67500+27*((j-1)/62)+offset3 ((j-1)%62)

def nth3 (j : ℕ) :=
  beginCell (label3 j)+((j-1)%62+1-subtotal (label3 j))

theorem offset_table : ∀ i : Fin 62, offset3 i.val < 27 ∧
    subtotal (offset3 i.val) ≤ i.val ∧
    i.val < subtotal (offset3 i.val)+runLength (offset3 i.val) := by
  decide

theorem label_facts (j : ℕ) :
    67500 ≤ label3 j ∧ label3 j/27=2500+(j-1)/62 ∧
    subtotal (label3 j) ≤ (j-1)%62 ∧
    (j-1)%62 < subtotal (label3 j)+runLength (label3 j) := by
  obtain ⟨a,b,c⟩ := offset_table ⟨(j-1)%62,by omega⟩
  dsimp only at a b c
  have e : label3 j%27=offset3 ((j-1)%62) := by unfold label3;omega
  have d : subtotal (label3 j)=subtotal (offset3 ((j-1)%62)) := by
    unfold subtotal
    rw [e,Nat.mod_eq_of_lt a]
  have t : runLength (label3 j)=runLength (offset3 ((j-1)%62)) := by
    rw [← run_residue (label3 j),e]
  rw [d,t]
  exact ⟨by unfold label3;omega,by unfold label3;omega,b,c⟩

theorem nth3_spec (p : 0 < j) :
    675000001 ≤ nth3 j ∧ (betweenSet (nth3 j) 2).ncard=3 ∧ count3 (nth3 j)=j := by
  obtain ⟨a,b,c,d⟩ := label_facts j
  have u : 0 < (j-1)%62+1-subtotal (label3 j) := by omega
  have v : (j-1)%62+1-subtotal (label3 j) ≤ runLength (label3 j) := by omega
  have t := next_in_block a u v
  refine ⟨t.1,t.2.2,?_⟩
  rw [nth3,count_at_offset a u v]
  have g := full_formula a
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
