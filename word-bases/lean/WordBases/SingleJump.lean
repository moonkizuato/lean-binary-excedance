module
public import WordBases.SingleStable

/-! Strict growth is possible for five rows even when every word
has at most one zero. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows Multiplicity Finset

def jumpProfile : Fin 5 → ℕ := ![2,2,3,4,4]
def jumpWords : Fin 5 → ℕ := ![11,13,23,31,62]

set_option maxHeartbeats 4000000 in
theorem jump_det : (Tiles.diagonal 1 jumpWords).det=1 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_five]
  simp only [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  decide +kernel

theorem jump_mem : codes jumpWords ∈ single 1 jumpProfile := by
  refine ⟨⟨jumpWords,by rw [jump_det];decide,by decide +kernel,rfl⟩,?_⟩
  have b : ∀ i, jumpWords i < 2^(wt (jumpWords i)+1) := by decide +kernel
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact b i

theorem jump_extra : codes jumpWords ∉ up '' single 0 jumpProfile := by
  rintro ⟨S,_,e⟩
  have t : 62 ∈ up S := by
    rw [e]
    exact mem_image.mpr ⟨4,mem_univ _,rfl⟩
  obtain ⟨i,_,h⟩ := mem_image.mp t
  change 2*i+1=62 at h
  omega

theorem jump_strict : (single 0 jumpProfile).ncard < (single 1 jumpProfile).ncard := by
  have h : ∀ i, jumpProfile i<5 := by decide +kernel
  rw [← up_injective.injOn.ncard_image (s:=single 0 jumpProfile)]
  apply Set.ncard_lt_ncard _ (single_finite h 1)
  exact ⟨single_lift h 0,fun a => jump_extra (a jump_mem)⟩

end WordBases.Pieces.WindowPoly
