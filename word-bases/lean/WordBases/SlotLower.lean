module
public import WordBases.Aligned
public import WordBases.ThreeStable

/-! The slot product is a lower bound under the one-zero restriction,
even at a nonzero offset. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows Runs Finset
variable {n : ℕ} {c : Fin n → ℕ}

theorem aligned_subset (c : Fin n → ℕ) :
    distinct n ∩ Multiplicity.fiber c ⊆ single 0 c := by
  rintro S ⟨d,W,w,b,e⟩
  refine ⟨⟨W,?_,?_,e⟩,?_⟩
  · have eq : Tiles.diagonal 0 W = blockMatrix W := by
      ext i j
      simp [Tiles.diagonal,blockMatrix]
    rw [eq]
    exact ((unit_iff_blocks _).mp w).2
  · intro i
    simp only [b,raised,zero_add]
  · rw [distinct_eq_range] at d
    obtain ⟨a,rfl⟩ := d
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact letter_small (a i).val i.val

/-- Number of assignments after forgetting the order of rows of a given weight. -/
def slots (c : Fin n → ℕ) :=
  (∏ i, (c i+1-i.val)) / (∏ j : Fin n, (#{i | c i=j.val}).factorial)

theorem slots_le (m : ℕ) (h : c ∈ Profiles.allowed n) : slots c ≤ (single m c).ncard := by
  have a : c ∈ Profiles.actual n := by rw [Profiles.actual_eq]; exact h
  rw [slots,← Allotment.aligned_count a]
  exact (Set.ncard_le_ncard (aligned_subset c) (single_finite (fun i => (h.2 i).2) 0)).trans
    (zero_le_offset m (fun i => (h.2 i).2))

end WordBases.Pieces.WindowPoly
