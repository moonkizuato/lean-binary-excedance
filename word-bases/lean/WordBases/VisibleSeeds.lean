module
public import WordBases.Visible

/-! The two-, three- and four-word seed collections, with actual sorted
weights and a five-bit excess budget. Only lower bounds are used. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs Multiplicity Profiles Finset
variable {m L : ℕ}

theorem small_visible (small : m ≤ 4) (X : Fin m → ℕ) (u : Sharp.IsUnitFamily X)
    (len : ∀ i, X i < 2^L) : codes X ∈ visible m L := by
  let σ := Tuple.sort (wt ∘ X)
  let b := (wt ∘ X) ∘ σ
  have good : Sharp.IsUnitFamily (X ∘ σ) := by
    rw [unit_iff_blocks,Large.block_permuted]
    exact ⟨fun _ => u.1 _,((unit_iff_blocks _).mp u).2⟩
  have h : b ∈ actual m := ⟨Tuple.monotone_sort _,X ∘ σ,good,fun _ => rfl⟩
  have p := Short.base small ((actual_eq m) ▸ h)
  refine ⟨b,p,p,⟨X ∘ σ,good,fun _ => rfl,(Large.codes_permuted X σ).symm⟩,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact len i

theorem initial_two : 2 ≤ (visible 2 7).ncard := by
  let a : Fin 2 → ℕ := ![0,1]
  let b : Fin 2 → ℕ := ![1,2]
  have ua : Sharp.IsUnitFamily a := by rw [unit_iff_blocks,Matrix.det_fin_two]; decide +kernel
  have ub : Sharp.IsUnitFamily b := by rw [unit_iff_blocks,Matrix.det_fin_two]; decide +kernel
  have sub : ({codes a,codes b} : Set (Finset ℕ)) ⊆ visible 2 7 := by
    intro x hx
    rcases (show x=codes a ∨ x=codes b from hx) with rfl|rfl
    · exact small_visible (by decide) a ua (by decide +kernel)
    · exact small_visible (by decide) b ub (by decide +kernel)
  have ne : codes a ≠ codes b := by decide +kernel
  exact (Set.ncard_pair ne).symm.trans_le (Set.ncard_le_ncard sub (collection_finite _ _))

private def three (t : Triple) : Fin 3 → ℕ := ![t.1,t.2.1,t.2.2]

theorem initial_three : 16 ≤ (visible 3 8).ncard := by
  let A := (catalogue.map (fun t => codes (three t))).toFinset
  have size : #A=16 := by decide +kernel
  have length : ∀ t ∈ catalogue, ∀ i, three t i < 2^8 := by decide +kernel
  have sub : (↑A : Set (Finset ℕ)) ⊆ visible 3 8 := by
    intro x hx
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (show x ∈ A from hx))
    exact small_visible (by decide) (three t) ((three_iff _).mpr (.inl h)) (length t h)
  rw [← size,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard sub (collection_finite _ _)

set_option maxHeartbeats 4000000 in
theorem initial_four : 130 ≤ (visible 4 9).ncard := by
  let A := (examples4.map (fun t => codes (family4 t))).toFinset
  have size : #A=130 := by
    rw [List.toFinset_card_of_nodup examples4_count.2,List.length_map,examples4_count.1]
  have length : ∀ t ∈ examples4, ∀ i, family4 t i < 2^9 := by decide +kernel
  have sub : (↑A : Set (Finset ℕ)) ⊆ visible 4 9 := by
    intro x hx
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (show x ∈ A from hx))
    exact small_visible (by decide) (family4 t) (examples4_unit h) (length t h)
  rw [← size,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard sub (collection_finite _ _)

end WordBases.Pieces
