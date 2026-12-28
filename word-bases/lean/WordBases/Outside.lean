module
public import WordBases.Aligned
public import WordBases.Products

/-! Count the sets missed by restricting to distinct final runs. -/
@[expose] public section
namespace WordBases
namespace Allotment
open Runs Profiles Multiplicity Finset
open scoped ENat
variable {m : ℕ} {b : Fin m → ℕ}

def alignedNumber (b : Fin m → ℕ) : ℕ :=
  (∏ i, (b i+1-i.val)) / (∏ j : Fin m, (#{i | b i=j.val}).factorial)

theorem limited_finite (b : Fin m → ℕ) (L : ℕ) : (limited b L).Finite := by
  apply (finite_toSet (range (2^L)).powerset).subset
  intro S h
  exact mem_powerset.mpr fun x hx => mem_range.mpr (h.2 x hx)

/-- Every aligned basis is already visible through length m. -/
theorem bounded_aligned (b : Fin m → ℕ) {L : ℕ} (l : m ≤ L) :
    limited b L ∩ distinct m = distinct m ∩ fiber b := by
  ext S
  constructor
  · exact fun h => ⟨h.2,h.1.1⟩
  · rintro ⟨a,h⟩
    refine ⟨⟨h,?_⟩,a⟩
    rw [distinct_eq_range] at a
    obtain ⟨p,rfl⟩ := a
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact lt_of_lt_of_le (realize_length p i) (Nat.pow_le_pow_right (by decide) l)

/-- The missed count is the finite total minus the explicit formula. -/
theorem repeated_count (ok : b ∈ actual m) {L : ℕ} (h : m ≤ L) :
    (limited b L \ distinct m).ncard = (limited b L).ncard - alignedNumber b := by
  have e : limited b L \ distinct m = limited b L \ (limited b L ∩ distinct m) := by
    ext S
    simp only [Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  rw [e,Set.ncard_sdiff Set.inter_subset_left ((limited_finite b L).subset Set.inter_subset_left),
    bounded_aligned _ h,aligned_count ok]
  rfl

/-- A lower bound that needs no knowledge of the full basis count. -/
theorem repeated_lower (ok : b ∈ actual m) :
    score b - alignedNumber b ≤ (limited b (m+5) \ distinct m).ncard := by
  rw [repeated_count ok (by omega)]
  have h := blocks_bound ok
  rw [← (limited_finite _ _).cast_ncard_eq, Nat.cast_le] at h
  exact Nat.sub_le_sub_right h _

theorem four_example : (distinct 4 ∩ fiber ![2,3,3,3]).ncard = 3 := by
  have ok : ![2,3,3,3] ∈ actual 4 := by
    rw [actual_eq]
    constructor
    · intro i j; revert i j; decide
    · decide
  rw [aligned_count ok]
  decide +kernel

/-- At most two of the forty-two witnesses can be aligned. -/
theorem six_example :
    (distinct 6 ∩ fiber ![1,2,2,5,5,5]).ncard = 2 ∧
    40 ≤ (limited ![1,2,2,5,5,5] 11 \ distinct 6).ncard := by
  have ok : ![1,2,2,5,5,5] ∈ actual 6 := by
    rw [actual_eq]
    constructor
    · intro i j; revert i j; decide
    · decide
  constructor
  · rw [aligned_count ok]
    decide +kernel
  · exact le_trans (by decide +kernel) (repeated_lower ok)

end Allotment
end WordBases
