module
public import WordBases.Small
public import WordBases.Count

/-! Exact counts of unordered families, including the equal-weight specialization. -/
@[expose] public section
namespace WordBases
open SequenceProofs

private theorem singleton (X : Fin 1 → ℕ) : codes X = {X 0} := by
  ext a
  simp [codes]

theorem uniform_one : (uniformBases 1).ncard = 1 := by
  have e : uniformBases 1 = {{0}} := by
    ext S
    constructor
    · rintro ⟨X,h,_,rfl⟩
      simp only [Set.mem_singleton_iff,singleton,(one_iff X).mp h]
    · rintro (rfl : S = _)
      exact ⟨fun _ => 0,(one_iff _).mpr rfl,fun _ => wt_zero,(singleton (fun _ => 0)).symm⟩
  rw [e,Set.ncard_singleton]

private theorem pair (X : Fin 2 → ℕ) : codes X = {X 0,X 1} := by
  ext a
  simp [codes,Fin.exists_fin_succ,eq_comm]

theorem uniform_two : (uniformBases 2).ncard = 1 := by
  have e : uniformBases 2 = {{1,2}} := by
    ext S
    constructor
    · rintro ⟨X,h,w,rfl⟩
      rw [Set.mem_singleton_iff,pair]
      have h0 := w 0
      have h1 := w 1
      rcases (two_iff X).mp h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
      · rw [a,wt_zero] at h0; omega
      · rw [a,b]
      · rw [a,wt_zero] at h1; omega
      · rw [a,b,Finset.pair_comm]
    · rintro (rfl : S = _)
      exact ⟨![1,2],(two_iff _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)),by decide +kernel,
        (pair ![1,2]).symm⟩
  rw [e,Set.ncard_singleton]

private def unpack (u : Triple) : Finset ℕ := {u.1,u.2.1,u.2.2}

private theorem codes_three (X : Fin 3 → ℕ) : codes X = {X 0,X 1,X 2} := by
  ext a
  simp [codes,Fin.exists_fin_succ,eq_comm]

private theorem by_order (ts : List Triple) (X : Fin 3 → ℕ)
    (h : InSomeOrder (fun x y z => (x,y,z) ∈ ts) (X 0) (X 1) (X 2)) :
    codes X ∈ (ts.map unpack).toFinset := by
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  rcases h with h|h|h|h|h|h <;> refine ⟨_,h,?_⟩ <;>
    rw [codes_three] <;> ext a <;> simp only [unpack,Finset.mem_insert,Finset.mem_singleton] <;> tauto

private theorem realize (t : Triple) : unpack t = codes ![t.1,t.2.1,t.2.2] := by
  rw [codes_three]
  rfl

theorem all_three : (bases 3).ncard = 16 := by
  have e : bases 3 = (↑(catalogue.map unpack).toFinset : Set (Finset ℕ)) := by
    ext S
    constructor
    · rintro ⟨X,h,rfl⟩
      exact by_order _ _ ((three_iff _).mp h)
    · intro h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp
        (show S ∈ (catalogue.map unpack).toFinset from h))
      exact ⟨_,(three_iff ![t.1,t.2.1,t.2.2]).mpr (Or.inl ht),realize t⟩
  have nodup : (catalogue.map unpack).Nodup := catalogue_size.2.1
  rw [e,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup,List.length_map,catalogue_size.1]

theorem uniform_three : (uniformBases 3).ncard = 7 := by
  have e : uniformBases 3 = (↑(level3.map unpack).toFinset : Set (Finset ℕ)) := by
    ext S
    constructor
    · rintro ⟨X,h,w,rfl⟩
      exact by_order _ _ ((level3_iff _).mp ⟨h,w⟩)
    · intro h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp
        (show S ∈ (level3.map unpack).toFinset from h))
      obtain ⟨hu,hw⟩ := (level3_iff ![t.1,t.2.1,t.2.2]).mpr (Or.inl ht)
      exact ⟨_,hu,hw,realize t⟩
  have nodup : (level3.map unpack).Nodup := level3_count.2
  rw [e,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup,List.length_map,level3_count.1]

/-- Only the arity-four upper bound uses the explicit finite check. -/
theorem uniform_counts (checked : Large.finiteCheck = true) :
    (uniformBases 1).ncard = 1 ∧ (uniformBases 2).ncard = 1 ∧
    (uniformBases 3).ncard = 7 ∧ (uniformBases 4).ncard = 21 ∧
    ∀ m ≥ 5, (uniformBases m).Infinite :=
  ⟨uniform_one, uniform_two, uniform_three, uniform_four checked, fun _ hm => uniform_infinite hm⟩

/-- For nonempty full bases the last column forces a row of maximal weight. -/
theorem reaches_last {n : ℕ} {W : Fin (n+1) → ℕ} (h : Sharp.IsUnitFamily W) :
    ∃ i, wt (W i) = n := by
  by_contra none
  have nz := h.2
  have vanish (i : Fin (n+1)) : Sharp.prefixMatrix W i (Fin.last n) = 0 := by
    have hi := h.1 i
    have ne : wt (W i) ≠ n := fun e => none ⟨i,e⟩
    change (row (W i) n : ℤ) = 0
    rw [row_vanish (by omega),Nat.cast_zero]
  have e : (Sharp.prefixMatrix W).det = 0 := by
    rw [Matrix.det_succ_column _ (Fin.last n)]
    apply Finset.sum_eq_zero
    intro i _
    rw [vanish,mul_zero,zero_mul]
  rw [e] at nz
  norm_num at nz

/-- Equal Hamming weights alone suffice in the set definition. -/
theorem equal_weights_iff (n : ℕ) (S : Finset ℕ) :
    S ∈ uniformBases n ↔ ∃ W : Fin n → ℕ, Sharp.IsUnitFamily W ∧
      (∀ i j, wt (W i) = wt (W j)) ∧ S = codes W := by
  constructor
  · rintro ⟨W,h,w,rfl⟩
    exact ⟨W,h,fun i j => (w i).trans (w j).symm,rfl⟩
  · rintro ⟨W,h,w,rfl⟩
    refine ⟨W,h,?_,rfl⟩
    cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ n =>
      obtain ⟨j,hj⟩ := reaches_last h
      exact fun i => (w i j).trans hj

/-- The equality classification transfers directly to Gram minimizers
on the common Hamming level. -/
theorem uniform_gram (n : ℕ) :
    uniformBases (n+1) = {S | ∃ W : Fin (n+1) → ℕ, (∀ i, wt (W i) = n) ∧
      Sharp.G W = (Sharp.minimum (n+1) n : ℤ) ∧ S = codes W} := by
  ext S
  constructor
  · rintro ⟨W,h,w,rfl⟩
    exact ⟨W,w,(uniform_minimum w).mpr h,rfl⟩
  · rintro ⟨W,w,g,rfl⟩
    exact ⟨W,(uniform_minimum w).mp g,w,rfl⟩

end WordBases
