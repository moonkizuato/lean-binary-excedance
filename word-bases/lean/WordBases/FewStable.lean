module
public import WordBases.TwoCount

/-! No new set can arrive after a profile with one or two solutions.
This is a profile-specific strengthening of eventual stability. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
variable {n m : ℕ} {c : Fin n → ℕ}

theorem few_iff (m : ℕ) (a : c ∈ Profiles.allowed n) :
    (single m c).ncard ≤ 2 ↔ Flat c ∨ OneTwin c := by
  rw [← single_unique_iff m a.2,← single_two_iff m a]
  have p := (Set.ncard_pos (single_finite (fun i => (a.2 i).2) m)).mpr (single_nonempty m a.2)
  omega

private theorem few_all (a : c ∈ Profiles.allowed n) (few : (single m c).ncard ≤ 2) (q : ℕ) :
    (single q c).ncard = (single m c).ncard := by
  rcases (few_iff m a).mp few with h|h
  · rw [(single_unique_iff q a.2).mpr h,(single_unique_iff m a.2).mpr h]
  rw [h.count q,h.count m]

theorem few_stable (a : c ∈ Profiles.allowed n) (few : (single m c).ncard ≤ 2) (q : ℕ) :
    single q c=(up^[q]) '' single 0 c := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := fun i => (a.2 i).2
    have step : up '' single q c = single (q+1) c := by
      apply Set.eq_of_subset_of_ncard_le (single_lift h q) _ (single_finite h _)
      rw [up_injective.injOn.ncard_image,few_all a few (q+1),few_all a few q]
    rw [← step,ih,Set.image_image,Function.iterate_succ']
    rfl

theorem late_needs_three (a : c ∈ Profiles.allowed n) {q : ℕ} {S : Finset ℕ}
    (valid : S ∈ single q c) (late : S ∉ (up^[q]) '' single 0 c) :
    3 ≤ (single 0 c).ncard := by
  by_contra h
  exact late ((few_stable a (m:=0) (by omega) q) ▸ valid)

def fewLists (m n : ℕ) := {c ∈ Profiles.allowed n | (single m c).ncard ≤ 2}

theorem few_count (m n : ℕ) :
    (fewLists m (n+5)).ncard=(n+19)*2^n := by
  have e : fewLists m (n+5) = uniqueLists m (n+5) ∪ twoLists m (n+5) := by
    ext c
    rw [uniqueLists,Profiles.actual_eq]
    simp only [fewLists,twoLists,Set.mem_ofPred_eq,Set.mem_union]
    by_cases a : c ∈ Profiles.allowed (n+5)
    · simp only [a,true_and]
      rw [few_iff m a,single_unique_iff m a.2,single_two_iff m a]
    simp [a]
  have d : Disjoint (uniqueLists m (n+5)) (twoLists m (n+5)) := by
    rw [Set.disjoint_left]
    rintro c ⟨_,u⟩ ⟨_,t⟩
    omega
  rw [e,Set.ncard_union_eq d (uniqueLists_finite _ _) (twoLists_finite _ _),
    unique_count m (n+4),two_count,pow_add]
  ring

end WordBases.Pieces.WindowPoly
