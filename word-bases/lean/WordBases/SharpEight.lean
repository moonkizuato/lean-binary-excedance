module
public import WordBases.EightUpper
public import WordBases.EightBases

/-! Eight solutions at offset zero, with a new one at offset one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Eight
open SequenceProofs RisingRows Finset

theorem feasible : profile ∈ Profiles.allowed 8 := by
  constructor
  · intro i j
    exact (show ∀ i j, i≤j → profile i ≤ profile j by decide +kernel) i j
  · decide +kernel

theorem initial_list : single 0 profile = ↑initial := by
  have sub : ↑initial ⊆ single 0 profile := by
    intro S h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact starts_mem i
  apply (Set.eq_of_subset_of_ncard_le sub _ (single_finite (fun i => (feasible.2 i).2) 0)).symm
  rw [Set.ncard_coe_finset, initial_card]
  exact upper

theorem exactly_eight : (single 0 profile).ncard=8 := by
  rw [initial_list, Set.ncard_coe_finset, initial_card]

theorem rises : 9 ≤ (single 1 profile).ncard := by
  have b := fun i => (feasible.2 i).2
  have e : up '' single 0 profile ⊂ single 1 profile :=
    ⟨single_lift b 0,fun g => ninth_late (g ninth_mem)⟩
  have w := Set.ncard_lt_ncard e (single_finite b 1)
  rw [up_injective.injOn.ncard_image,exactly_eight] at w
  exact w

theorem threshold_upper {k : ℕ}
    (h : ∀ {n} (c : Fin n → ℕ), c ∈ Profiles.allowed n → ∀ q S,
      S ∈ single q c → S ∉ (up^[q]) '' single 0 c → k ≤ (single 0 c).ncard) :
    k ≤ 8 := by
  rw [← exactly_eight]
  exact h profile feasible 1 _ ninth_mem (by simpa using ninth_late)

end WordBases.Pieces.WindowPoly.Eight
