module
public import WordBases.TwinSlices

/-! Closed count for the two-solution profiles. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {n : ℕ}

private abbrev ByFirst (n : ℕ) := (k : Fin n) × ↥(sliceTwo n k.val)

private def forget (p : ByFirst n) : ↥(twoLists 0 n) :=
  ⟨p.2.val,p.2.property.1⟩

private theorem forget_injective : Function.Injective (forget (n:=n)) := by
  rintro ⟨i,⟨a,ha⟩⟩ ⟨j,⟨b,hb⟩⟩ h
  have e : a=b := congrArg Subtype.val h
  subst b
  have g : i=j := by
    rcases lt_trichotomy i.val j.val with lo|eq|hi
    · exact (ne_of_gt (hb.2.2 i lo) (ha.2.1 i rfl)).elim
    · exact Fin.ext eq
    exact (ne_of_gt (ha.2.2 j hi) (hb.2.1 j rfl)).elim
  subst j
  rfl

private theorem forget_surjective : Function.Surjective (forget (n:=n+1)) := by
  rintro ⟨c,h⟩
  let D := univ.filter (fun i : Fin (n+1) => c i=i.val)
  have endp : c (Fin.last n)=n := by
    have g := h.1.2 (Fin.last n)
    rw [Fin.val_last] at g
    omega
  have ne : D.Nonempty := ⟨Fin.last n,mem_filter.mpr ⟨mem_univ _,endp⟩⟩
  let k := D.min' ne
  have ek : c k=k.val := (mem_filter.mp (D.min'_mem ne)).2
  have f : FirstCut c k.val := by
    constructor
    · intro i eq
      rw [Fin.ext eq,ek]
    intro i le
    refine lt_of_le_of_ne (h.1.2 i).1 ?_
    intro eq
    have t : i ∈ D := mem_filter.mpr ⟨mem_univ _,eq.symm⟩
    have u : k.val≤ i.val := D.min'_le _ t
    omega
  exact ⟨⟨k,⟨c,h,f⟩⟩,rfl⟩

theorem twin_sum (n : ℕ) :
    (twoLists 0 (n+1)).ncard =
      (∑ j ∈ range (n+1), (twoLists 0 j).ncard) +
       ∑ j ∈ range (n+1), if 3≤j then (uniqueLists 0 (n-j)).ncard else 0 := by
  have h : (twoLists 0 (n+1)).ncard = ∑ k : Fin (n+1), (sliceTwo (n+1) k.val).ncard := by
    let finite (k : Fin (n+1)) : Finite ↥(sliceTwo (n+1) k.val) :=
      Set.finite_coe_iff.mpr ((twoLists_finite 0 (n+1)).subset (fun _ g => g.1))
    let e := Equiv.ofBijective (forget (n:=n+1)) ⟨forget_injective,forget_surjective⟩
    change Nat.card ↥(twoLists 0 (n+1)) =
      ∑ k : Fin (n+1), Nat.card ↥(sliceTwo (n+1) k.val)
    rw [← Nat.card_congr e]
    exact Nat.card_sigma
  rw [h,Fin.sum_univ_eq_sum_range (fun k => (sliceTwo (n+1) k).ncard)]
  rw [← sum_range_reflect (fun j => (twoLists 0 j).ncard),← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  rw [Nat.add_sub_cancel]
  exact slice_card (n+1) k (n-k) (by omega)

private theorem twin_zero : (twoLists 0 0).ncard=0 := by
  have e : twoLists 0 0=∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro c ⟨a,h⟩
    have := (single_unique_iff 0 a.2).mpr (fun i => Fin.elim0 i)
    omega
  rw [e,Set.ncard_empty]

private theorem unique_zero : (uniqueLists 0 0).ncard=1 := by
  have e : uniqueLists 0 0={fun _ => 0} := by
    rw [uniqueLists,Profiles.actual_eq]
    ext c
    constructor
    · intro _
      exact Set.mem_singleton_iff.mpr (funext fun i => Fin.elim0 i)
    intro _
    have a : c ∈ Profiles.allowed 0 :=
      ⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
    exact ⟨a,(single_unique_iff 0 a.2).mpr (fun i => Fin.elim0 i)⟩
  rw [e,Set.ncard_singleton]

theorem twin_sum_four (n : ℕ) :
    (twoLists 0 (n+4)).ncard =
      (∑ j ∈ range (n+4), (twoLists 0 j).ncard) +
      ∑ j ∈ range (n+1), (uniqueLists 0 j).ncard := by
  rw [twin_sum (n+3)]
  congr 1
  rw [show n+3+1=3+(n+1) by omega,sum_range_add]
  have z : (∑ j ∈ range 3, if 3≤j then (uniqueLists 0 (n+3-j)).ncard else 0)=0 := by
    exact sum_eq_zero fun j h => ite_eq_right (not_le.mpr (mem_range.mp h))
  rw [z,zero_add,← sum_range_reflect (fun j => (uniqueLists 0 j).ncard)]
  refine sum_congr rfl fun j _ => ?_
  rw [ite_eq_left (by omega),show n+3-(3+j)=n+1-1-j by omega]

theorem twin_step (n : ℕ) :
    (twoLists 0 (n+5)).ncard=2*(twoLists 0 (n+4)).ncard+2^n := by
  have a := twin_sum_four n
  have b := twin_sum_four (n+1)
  rw [show n+1+4=n+5 by omega,sum_range_succ _ (n+4),sum_range_succ _ (n+1),unique_count] at b
  omega

theorem twin_initial (m : ℕ) :
    (twoLists m 0).ncard=0 ∧ (twoLists m 1).ncard=0 ∧ (twoLists m 2).ncard=0 ∧
    (twoLists m 3).ncard=0 ∧ (twoLists m 4).ncard=1 := by
  have a := twin_sum 0
  have b := twin_sum 1
  have c := twin_sum 2
  have d := twin_sum_four 0
  norm_num [sum_range_succ,twin_zero,unique_zero] at a b c d
  simp only [twoLists_offset m]
  have a0 : (twoLists 0 1).ncard=0 := by
    rcases a with e|e
    · rw [show twoLists 0 1=∅ from e,Set.ncard_empty]
    exact (e (twoLists_finite _ _)).elim
  have a1 : (twoLists 0 2).ncard=0 := b.trans a0
  have a2 : (twoLists 0 3).ncard=0 := c.trans (by rw [a0,a1])
  have a3 : (twoLists 0 4).ncard=1 := d.trans (by rw [a0,a1,a2])
  exact ⟨twin_zero,a0,a1,a2,a3⟩

/-- At width w ≥ 5 there are (w-2) 2^(w-5) such profiles. -/
theorem two_count (m n : ℕ) : (twoLists m (n+5)).ncard=(n+3)*2^n := by
  rw [twoLists_offset]
  induction n with
  | zero =>
    rw [twin_step 0,(twin_initial 0).2.2.2.2]
    decide
  | succ n ih =>
    rw [twin_step,show n+1+4=n+5 by omega,ih,pow_succ]
    ring

end WordBases.Pieces.WindowPoly
