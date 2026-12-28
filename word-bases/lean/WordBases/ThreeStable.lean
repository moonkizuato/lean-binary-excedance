module
public import WordBases.ThreeHeads

/-! Closed counts and the strengthened obstruction to positive arrivals. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {n m : ℕ} {c : Fin n → ℕ}

theorem three_start : (threeLists 0 6).ncard=2 := by
  have e := three_sum 0
  have u := twin_sum_four 0
  obtain ⟨w,x,y,z,t⟩ := twin_initial 0
  rw [show 0+4=4 by rfl,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_zero,w,x,y,z,t,sum_range_succ,sum_range_zero] at u
  have g : (∑ j ∈ range (0+6), (threeLists 0 j).ncard)=0 := by
    refine sum_eq_zero fun j h => ?_
    rw [threeLists,short_empty (mem_range.mp h),Set.ncard_empty]
  rw [g,sum_range_succ,sum_range_zero] at e
  rw [Nat.zero_add 6] at e
  omega

theorem three_step (n : ℕ) :
    (threeLists 0 (n+7)).ncard=2*(threeLists 0 (n+6)).ncard+2*2^n := by
  have a := three_sum n
  have b := three_sum (n+1)
  rw [show n+1+6=n+7 by omega,sum_range_succ _ (n+6),sum_range_succ _ (n+1),unique_count] at b
  omega

/-- At total width N ≥ 6 there are exactly (N-4) times 2^(N-6) profiles
having three solutions. This includes both shortest pieces. -/
theorem three_count (m n : ℕ) : (threeLists m (n+6)).ncard=(n+2)*2^n := by
  rw [threeLists_offset]
  induction n with
  | zero => rw [three_start];decide
  | succ n ih =>
    rw [three_step,ih,pow_succ]
    ring

theorem three_vs_two (m n : ℕ) :
    (threeLists m (n+2)).ncard=2*(twoLists m n).ncard := by
  match n with
  | 0 | 1 | 2 | 3 =>
    rw [threeLists,short_empty (by decide),Set.ncard_empty]
    obtain ⟨a,b,c,d,_⟩ := twin_initial m
    omega
  | 4 => rw [threeLists_offset,three_start,(twin_initial m).2.2.2.2]
  | t+5 =>
    rw [show t+5+2=t+1+6 by omega,three_count,two_count,pow_succ]
    ring

def atMostThree (m n : ℕ) := {c ∈ Profiles.allowed n | (single m c).ncard ≤ 3}

theorem three_iff_le (m : ℕ) (a : c ∈ Profiles.allowed n) :
    (single m c).ncard≤3 ↔ Flat c ∨ OneTwin c ∨ OneTriple c := by
  rw [← or_assoc,← few_iff m a,← single_three_iff m a]
  omega

theorem three_stable (a : c ∈ Profiles.allowed n) (few : (single m c).ncard ≤ 3) (q : ℕ) :
    single q c=(up^[q]) '' single 0 c := by
  rcases lt_or_eq_of_le few with l|e
  · exact few_stable a (m:=m) (by omega) q
  induction q with
  | zero => simp
  | succ q ih =>
    have h := fun i => (a.2 i).2
    have step : up '' single q c=single (q+1) c := by
      apply Set.eq_of_subset_of_ncard_le (single_lift h q) _ (single_finite h _)
      rw [up_injective.injOn.ncard_image,(single_three_all m (q+1) a).mp e,
        (single_three_all m q a).mp e]
    rw [← step,ih,Set.image_image,Function.iterate_succ']
    rfl

theorem late_needs_four (a : c ∈ Profiles.allowed n) {q : ℕ} {S : Finset ℕ}
    (valid : S ∈ single q c) (late : S ∉ (up^[q]) '' single 0 c) :
    4 ≤ (single 0 c).ncard := by
  by_contra h
  exact late ((three_stable a (m:=0) (by omega) q) ▸ valid)

theorem atMostThree_count (m n : ℕ) :
    (atMostThree m (n+6)).ncard=3*(n+14)*2^n := by
  have e : atMostThree m (n+6)=fewLists m (n+6) ∪ threeLists m (n+6) := by
    ext c
    simp only [atMostThree,fewLists,threeLists,exactLists,Set.mem_union,Set.mem_ofPred_eq]
    by_cases g : c ∈ Profiles.allowed (n+6)
    · simp only [g,true_and]
      omega
    simp [g]
  have d : Disjoint (fewLists m (n+6)) (threeLists m (n+6)) := by
    rw [Set.disjoint_left]
    rintro c ⟨_,g⟩ ⟨_,h⟩
    omega
  have fin : (fewLists m (n+6)).Finite :=
    (allowed_finite _).subset fun _ h => h.1
  rw [e,Set.ncard_union_eq d fin (exact_finite _ _ _),three_count,
    show n+6=n+1+5 by omega,few_count,pow_succ]
  ring

end WordBases.Pieces.WindowPoly
