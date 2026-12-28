module
public import WordBases.SingleTwo

/-! Counting possible first pieces. The offset vanishes from the
classification but is kept in the determinant factorization. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {n r s m : ℕ}

def twoLists (m n : ℕ) :=
  {c ∈ Profiles.allowed n | (single m c).ncard=2}

def firstHeads (n count : ℕ) :=
  {c ∈ Profiles.allowed n | Whole c ∧ (single 0 c).ncard=count}

theorem allowed_finite (n : ℕ) : (Profiles.allowed n).Finite := by
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun x : ↥(Profiles.allowed n) =>
    fun i : Fin n => (⟨x.val i,(x.property.2 i).2⟩:Fin n))
  exact fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

theorem twoLists_offset (m n : ℕ) : twoLists m n=twoLists 0 n := by
  ext c
  simp only [twoLists,Set.mem_ofPred_eq]
  exact and_congr_right fun h => single_two_all m 0 h

theorem twoLists_finite (m n : ℕ) : (twoLists m n).Finite :=
  (allowed_finite n).subset fun _ h => h.1

theorem uniqueLists_finite (m n : ℕ) : (uniqueLists m n).Finite := by
  rw [uniqueLists,Profiles.actual_eq]
  exact (allowed_finite n).subset fun _ h => h.1

theorem firstHeads_finite (n count : ℕ) : (firstHeads n count).Finite :=
  (allowed_finite n).subset fun _ h => h.1

theorem flat_head (n : ℕ) :
    firstHeads (n+1) 1 = {fun _ : Fin (n+1) => n} := by
  ext c
  constructor
  · rintro ⟨a,g,u⟩
    have f := (single_unique_iff 0 a.2).mp u
    apply Set.mem_singleton_iff.mpr
    funext i
    have := a.2 i
    change c i=n
    by_contra ne
    have t := endpoint_cross g a.2 i (by omega)
    exact t.2.2.ne' (f _ _ t.1.le t.2.1)
  · rintro (rfl : c=(fun _ => n))
    have a : (fun _ : Fin (n+1) => n) ∈ Profiles.allowed (n+1) :=
      ⟨monotone_const,fun i => by change i.val≤n ∧ n<n+1;omega⟩
    exact ⟨a,fun i h => by change i.val<n;omega,
      (single_unique_iff 0 a.2).mpr (fun _ _ _ _ => rfl)⟩

theorem twin_allowed (n : ℕ) : twinProfile n ∈ Profiles.allowed (n+2) := by
  refine ⟨?_,twin_bounds n⟩
  intro i j le
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [twinProfile,Fin.cons_zero,Fin.cons_succ,Fin.le_def,Fin.val_zero,Fin.val_succ] at le ⊢ <;> omega

theorem twin_whole (n : ℕ) : Whole (twinProfile n) := by
  intro i lo
  cases i using Fin.cases <;>
    simp only [twinProfile,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ] at lo ⊢ <;> omega

theorem twin_head (n : ℕ) :
    (firstHeads (n+1) 2).ncard=if 3≤n then 1 else 0 := by
  cases n with
  | zero =>
    have e : firstHeads (0+1) 2=∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro c ⟨a,_,h⟩
      have f : Flat c := fun i j _ _ => congrArg c (show j=i by omega)
      have := (single_unique_iff 0 a.2).mpr f
      omega
    rw [e,Set.ncard_empty];rfl
  | succ n =>
    by_cases big : 2≤n
    · have e : firstHeads (n+2) 2={twinProfile n} := by
        ext c
        constructor
        · rintro ⟨a,g,t⟩
          exact (core_shape a g t).1
        rintro (rfl : c=twinProfile n)
        exact ⟨twin_allowed _,twin_whole _,twin_count _ big⟩
      rw [e,Set.ncard_singleton,ite_eq_left (by omega)]
    have e : firstHeads (n+2) 2=∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro c ⟨a,g,t⟩
      exact big (core_shape a g t).2
    rw [e,Set.ncard_empty,ite_eq_right (by omega)]

end WordBases.Pieces.WindowPoly
