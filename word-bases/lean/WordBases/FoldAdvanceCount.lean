module
public import WordBases.FoldAdvanceBlocks

/-! Partition the exceptional lengths by their nominal index. Only the last block can be incomplete. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def triples (n : ℕ) :=
  (Icc 675000001 n).filter fun i => (betweenSet i 2).ncard=3

def chunk (n m : ℕ) := Ioc (beginCell m) (min n (endBlock m))

def fullCount (m : ℕ) := ∑ i ∈ Ico 67500 m, runLength i

def partialCount (n m : ℕ) := min n (endBlock m)-beginCell m

theorem mem_chunk : i ∈ chunk n m ↔ i ≤ n ∧ shortBlock m i := by
  rw [chunk,mem_Ioc,le_min_iff,block_iff]
  omega

theorem union_chunks (n : ℕ) :
    triples n=(Ico 67500 (tick n 2+1)).biUnion (chunk n) := by
  ext i
  rw [triples,mem_filter,mem_Icc,mem_biUnion]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have q : tick i 2 ≤ tick n 2 := by
      rw [tick_second]
      have g := (tick_second i _).mp (le_refl (tick i 2))
      unfold level at *
      omega
    exact ⟨tick i 2,mem_Ico.mpr ⟨tick_min a,by omega⟩,
      mem_chunk.mpr ⟨b,(second_three a).mp c⟩⟩
  rintro ⟨m,t,a⟩
  obtain ⟨b,d⟩ := mem_chunk.mp a
  have p := (mem_Ico.mp t).1
  have e := (begin_bound p).trans (block_iff.mp d).1.le
  exact ⟨⟨e,b⟩,(three_iff e).mpr ⟨_,p,d⟩⟩

theorem chunks_disjoint (n k : ℕ) :
    (↑(Ico 67500 k) : Set ℕ).PairwiseDisjoint (chunk n) := by
  rw [pairwiseDisjoint_iff]
  rintro i p j q ⟨m,e⟩
  have a := (mem_chunk.mp (mem_inter.mp e).1).2
  have b := (mem_chunk.mp (mem_inter.mp e).2).2
  exact (unique_label (mem_Ico.mp p).1 a).symm.trans (unique_label (mem_Ico.mp q).1 b)

theorem partial_eq (n m : ℕ) : #(chunk n m)=partialCount n m := by
  rw [chunk,Nat.card_Ioc,partialCount]

theorem count_chunks (h : 675000001 ≤ n) :
    #(triples n)=fullCount (tick n 2)+partialCount n (tick n 2) := by
  rw [union_chunks n,card_biUnion (chunks_disjoint _ _),
    sum_Ico_succ_top (tick_min h),partial_eq,fullCount]
  apply congrArg (· + partialCount n (tick n 2))
  refine sum_congr rfl ?_
  intro i t
  obtain ⟨a,b⟩ := mem_Ico.mp t
  rw [partial_eq,partialCount,min_eq_right (cell_below a b),runLength]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
