module
public import WordBases.NineUpper

/-! Exact classification for the growing example. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Nine
open Eight (profile feasible ninth ninth_mem ninth_late exactly_eight)

/-- Beyond a point at which a uniform upper bound is attained, the
sets at all future offsets are the images of that one list. -/
theorem lift_from_cap {n m : ℕ} {c : Fin n → ℕ} (ok : c ∈ Profiles.allowed n)
    (cap : ∀ t, (single (m+t) c).ncard ≤ (single m c).ncard) (t : ℕ) :
    single (m+t) c = (up^[t]) '' single m c := by
  have top := fun i => (ok.2 i).2
  induction t with
  | zero => simp
  | succ t ih =>
    have e : up '' single (m+t) c = single (m+t+1) c := by
      apply Set.eq_of_subset_of_ncard_le (single_lift top _) _ (single_finite top _)
      rw [up_injective.injOn.ncard_image,ih,(up_injective.iterate t).injOn.ncard_image]
      exact cap (t+1)
    rw [← Nat.add_assoc,← e,ih,Set.image_image,Function.iterate_succ']
    rfl

theorem single_insert :
    single 1 profile = insert (codes ninth) (up '' single 0 profile) := by
  have top := fun i => (feasible.2 i).2
  refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset ninth_mem (single_lift top 0))
    ?_ (single_finite top 1)).symm
  rw [Set.ncard_insert_of_notMem ninth_late ((single_finite top 0).image up),
    up_injective.injOn.ncard_image,exactly_eight]
  exact upper _

theorem exactly_nine (t : ℕ) : (single (t+1) profile).ncard=9 := by
  have e := le_antisymm (upper 1) Eight.rises
  have h := lift_from_cap (m:=1) feasible (fun j => (upper (1+j)).trans e.ge) t
  rw [Nat.add_comm t,h,(up_injective.iterate t).injOn.ncard_image,e]

theorem complete_list (t : ℕ) :
    single (t+1) profile =
      insert ((up^[t]) (codes ninth)) ((up^[t+1]) '' single 0 profile) := by
  have h := lift_from_cap (m:=1) feasible
    (fun j => (upper (1+j)).trans (exactly_nine 0).ge) t
  rw [Nat.add_comm t 1,h,single_insert,Set.image_insert_eq,Set.image_image,
    Nat.add_comm 1 t,Function.iterate_succ]
  rfl

end WordBases.Pieces.WindowPoly.Nine
