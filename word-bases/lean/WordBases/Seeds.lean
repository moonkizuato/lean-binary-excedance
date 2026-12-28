module
public import WordBases.Multiplicity

/-! The small examples for the multiplicity gap, and sharpness in arity three.
All finite calculations in this file are reduced in the kernel. -/
@[expose] public section
namespace WordBases
namespace Multiplicity
open SequenceProofs Finset
open scoped ENat

theorem six_start : many ![1,2,2] 6 := by
  refine ⟨![![2,5,3],![1,3,6],![2,3,6],![2,5,6],![4,5,6],![2,3,12]],
    by decide +kernel,?_⟩
  simp only [unit_iff_blocks]
  decide +kernel

theorem seven_start : many ![2,2,2] 7 := by
  refine ⟨![![5,3,6],![3,6,10],![5,6,10],![9,12,10],![5,6,20],![9,48,10],![9,12,136]],
    by decide +kernel,?_⟩
  simp only [unit_iff_blocks]
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem seven_four (a : ℕ) (ha : a ≤ 2) : many ![a,2,3,3] 7 := by
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl
  · refine ⟨![![0,5,7,11],![0,3,7,13],![0,5,7,13],![0,5,11,13],
      ![0,9,11,13],![0,9,7,22],![0,5,7,25]],by decide +kernel,?_⟩
    simp only [unit_iff_blocks,volume_eq]
    decide +kernel
  · refine ⟨![![1,6,7,11],![2,5,7,11],![2,6,7,11],![2,12,7,11],
      ![2,3,7,13],![2,5,7,13],![2,5,11,13]],by decide +kernel,?_⟩
    simp only [unit_iff_blocks,volume_eq]
    decide +kernel
  · refine ⟨![![5,6,7,11],![6,10,7,11],![3,6,7,13],![5,6,7,13],
      ![5,6,11,13],![6,9,11,13],![3,5,7,14]],by decide +kernel,?_⟩
    simp only [unit_iff_blocks,volume_eq]
    decide +kernel

private def unpack (u : Triple) : Finset ℕ := {u.1,u.2.1,u.2.2}

private theorem triple_codes (X : Fin 3 → ℕ) : codes X = {X 0,X 1,X 2} := by
  ext a
  simp [codes,Fin.exists_fin_succ,eq_comm]

private theorem copy {X : Fin 3 → ℕ} (u : Sharp.IsUnitFamily X) :
    ∃ t ∈ catalogue, codes X = unpack t := by
  have h := (three_iff _).mp u
  rcases h with h|h|h|h|h|h <;> refine ⟨_,h,?_⟩ <;>
    rw [triple_codes] <;> ext a <;> simp only [unpack,mem_insert,mem_singleton] <;> tauto

private def mixed := (catalogue.filter (fun t =>
  decide (∀ x ∈ unpack t, 1 ≤ wt x) &&
  decide (∃ x ∈ unpack t, wt x = 1) &&
  decide (∃ x ∈ unpack t, ∃ y ∈ unpack t, wt x = 2 ∧ wt y = 2 ∧ x ≠ y))).map unpack

theorem six_exact : (fiber ![1,2,2]).encard = 6 := by
  refine le_antisymm ?_ (by simpa using six_start.total)
  have sub : fiber ![1,2,2] ⊆ (↑mixed.toFinset : Set (Finset ℕ)) := by
    rintro S ⟨X,u,w,rfl⟩
    obtain ⟨t,ht,e⟩ := copy u
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,?_⟩,e.symm⟩)
    have a : wt (X 0)=1 := w 0
    have c : wt (X 1)=2 := w 1
    have d : wt (X 2)=2 := w 2
    have ne : X 1 ≠ X 2 := by
      intro he
      have det0 : (blockMatrix X).det = 0 := by
        apply Matrix.det_zero_of_row_eq (by decide : (1:Fin 3)≠2)
        funext j
        simp [blockMatrix,he]
      have z := ((unit_iff_blocks _).mp u).2
      rw [det0] at z
      norm_num at z
    simp only [← e,triple_codes,decide_eq_true_eq,Bool.and_eq_true]
    refine ⟨⟨?_,⟨_,mem_insert_self _ _,a⟩⟩,⟨X 1,by simp,X 2,by simp,c,d,ne⟩⟩
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> omega
  have t := Set.encard_le_encard sub
  rwa [Set.encard_coe_eq_coe_finsetCard,
    show mixed.toFinset.card = 6 by decide +kernel, Nat.cast_ofNat] at t

private def common (L : ℕ) := (catalogue.filter (fun t =>
  decide (∀ x ∈ unpack t, wt x=2 ∧ x<2^L))).map unpack

/-- No smaller common excess works for threshold k. -/
theorem sharp {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 7) :
    (k : ℕ∞) ≤ (fiber ![2,2,2]).encard ∧
    (limited ![2,2,2] (3+extra (k-1)-1)).encard < (k : ℕ∞) := by
  refine ⟨(Nat.cast_le.mpr hi).trans seven_start.total,?_⟩
  let L := 3+extra (k-1)-1
  have sub : limited ![2,2,2] L ⊆ (↑(common L).toFinset : Set (Finset ℕ)) := by
    rintro S ⟨⟨X,u,w,rfl⟩,bound⟩
    obtain ⟨t,ht,e⟩ := copy u
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,?_⟩,e.symm⟩)
    apply decide_eq_true
    rw [← e]
    intro x hx
    refine ⟨?_,bound _ hx⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact w 0
    · exact w 1
    · exact w 2
  refine lt_of_le_of_lt (Set.encard_le_encard sub) ?_
  rw [Set.encard_coe_eq_coe_finsetCard,Nat.cast_lt]
  unfold L
  rcases (show k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Multiplicity
end WordBases
