module
public import WordBases.Insertion

/-! Finite fibers among sorted profiles have exponentially small density.
All counts and bounds below are integral. -/
@[expose] public section
namespace WordBases
namespace Rays
open Finset Profiles Multiplicity
variable {m : ℕ}

/-- The exceptional profiles at size m, including only feasible lists. -/
def exceptions (m : ℕ) : Set (Fin m → ℕ) :=
  {b | b ∈ allowed m ∧ (fiber b).Finite}

private def freq (b : Fin m → ℕ) (j : Fin m) :=
  (univ.filter (fun i => b i = j.val)).card

private theorem total {b : Fin m → ℕ} (ok : b ∈ allowed m) :
    ∑ j, freq b j = m := by
  let f (i : Fin m) : Fin m := ⟨b i,(ok.2 i).2⟩
  have e := card_eq_sum_card_fiberwise (f:=f) (s:=univ) (t:=univ) (fun _ _ => mem_univ _)
  rw [card_univ,Fintype.card_fin] at e
  symm
  refine e.trans (sum_congr rfl fun j _ => ?_)
  unfold freq
  congr 1

private theorem cumulative (b : Fin m → ℕ) (u : Fin m) :
    (univ.filter (fun i => b i ≤ u.val)).card =
    ∑ j ∈ univ.filter (fun j : Fin m => j ≤ u), freq b j := by
  let s := univ.filter (fun i => b i ≤ u.val)
  let f (i : Fin m) : Fin m := if e : b i < m then ⟨b i,e⟩ else u
  have h : Set.MapsTo f ↑s ↑(univ.filter (fun j : Fin m => j ≤ u)) := by
    intro i hi
    have le := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [show f i = ⟨b i,by omega⟩ from dite_eq_left (by omega)]
    exact le
  refine (card_eq_sum_card_fiberwise h).trans (sum_congr rfl fun j hj => ?_)
  have le := (mem_filter.mp hj).2
  rw [Fin.le_def] at le
  unfold freq
  congr 1
  ext i
  simp only [s,mem_filter,mem_univ,true_and,f,Fin.ext_iff]
  split
  · dsimp only
    omega
  · omega

private theorem lower {b c : Fin m → ℕ} (hb : b ∈ allowed m) (hc : c ∈ allowed m)
    (same : ∀ j, freq b j = freq c j) (i : Fin m) : b i ≤ c i := by
  by_contra! ne
  let u : Fin m := ⟨c i,(hc.2 i).2⟩
  have proper : univ.filter (fun x => b x ≤ u.val) ⊂ univ.filter (fun x => c x ≤ u.val) := by
    constructor
    · intro x hx
      have hx' : b x ≤ c i := (mem_filter.mp hx).2
      have lt : x < i := lt_of_not_ge fun h => ne.not_ge ((hb.1 h).trans hx')
      exact mem_filter.mpr ⟨mem_univ _,hc.1 lt.le⟩
    · intro h
      exact ne.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,le_rfl⟩))).2
  have lt := card_lt_card proper
  rw [cumulative,cumulative] at lt
  exact lt.ne (sum_congr rfl fun j _ => same j)

private def encode (b : ↥(exceptions m)) (j : Fin m) : Fin 5 :=
  ⟨freq b.val j,lt_of_not_ge fun h => five b.property.1 j.val h b.property.2⟩

private theorem encode_inj : Function.Injective (encode (m:=m)) := by
  intro b c e
  have s (j : Fin m) : freq b.val j = freq c.val j := congrArg Fin.val (congrFun e j)
  refine Subtype.ext (funext fun i => le_antisymm ?_ ?_)
  · exact lower b.property.1 c.property.1 s i
  · exact lower c.property.1 b.property.1 (fun j => (s j).symm) i

def cost (a d : ℕ) (t : Fin 5) := a^(4-t.val)*d^t.val

private theorem cost_hist (a d : ℕ) (b : ↥(exceptions m)) :
    ∏ j, cost a d (encode b j) = (a^3*d)^m := by
  have h : ∑ j, (encode b j).val = m := total b.property.1
  have z : ∑ j, (4-(encode b j).val) = 3*m := by
    have h' : ∑ j, (4-(encode b j).val) + ∑ j, (encode b j).val = 4*m := by
      rw [← sum_add_distrib]
      have eq (j : Fin m) : 4-(encode b j).val + (encode b j).val = 4 := by omega
      simp only [eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    omega
  simp only [cost,prod_mul_distrib,prod_pow_eq_pow_sum,h,z,mul_pow,pow_mul]

/-- Weight each histogram by a product over its multiplicities. -/
theorem weighted (m a d : ℕ) :
    (exceptions m).ncard * (a^3*d)^m ≤ (∑ i, cost a d i)^m := by
  classical
  let ft : Fintype ↥(exceptions m) := Fintype.ofInjective encode encode_inj
  let pool := univ.image (encode (m:=m))
  let w (x : Fin m → Fin 5) := ∏ j, cost a d (x j)
  calc
    _ = ∑ x ∈ pool, w x := by
      unfold pool
      rw [sum_image encode_inj.injOn]
      change Nat.card ↥(exceptions m) * (a^3*d)^m = _
      simp only [w,cost_hist,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ ∑ x, w x := sum_le_sum_of_subset (subset_univ pool)
    _ = _ := by
      have h := Fintype.prod_sum (κ:=fun _ : Fin m => Fin 5)
        (fun (_ : Fin m) (i : Fin 5) => cost a d i)
      simpa [w] using h.symm

theorem finite_bound (m : ℕ) :
    (exceptions m).ncard * 1372^m ≤ 5261^m := by
  have h := weighted m 7 4
  rw [show (∑ i, cost 7 4 i) = 5261 from by decide +kernel] at h
  exact h

/-- The proportion of finite fibers is bounded by a quadratic polynomial
times (5261/5488)^m, stated without division. -/
theorem exponential (m : ℕ) :
    (exceptions m).ncard * 5488^m ≤
      (actual m).ncard * ((2*m+1)*(m+1)*5261^m) := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  rw [← succ_mul_catalan_eq_centralBinom] at h
  rw [count]
  calc
    _ = (exceptions m).ncard * 1372^m * 4^m := by
      rw [mul_assoc,← mul_pow]
      rfl
    _ ≤ 5261^m * ((2*m+1)*((m+1)*catalan m)) := Nat.mul_le_mul (finite_bound m) h
    _ = _ := by ac_rfl

private theorem factor_step {m : ℕ} (large : 451 ≤ m) :
    (m+2)*((2*(m+1)+1)*(m+2))*5261 ≤ (m+1)*((2*m+1)*(m+1))*5488 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le large
  ring_nf
  gcongr <;> decide

private theorem factor {m : ℕ} (large : 451 ≤ m) :
    (m+1)*((2*m+1)*(m+1)*5261^m) ≤ 5488^m := by
  induction m, large using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = (m+2)*((2*(m+1)+1)*(m+2))*5261 * 5261^m := by ac_rfl
      _ ≤ (m+1)*((2*m+1)*(m+1))*5488 * 5261^m := Nat.mul_le_mul_right _ (factor_step hm)
      _ = (m+1)*((2*m+1)*(m+1)*5261^m)*5488 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- For m at least 451, the exceptional fraction is at most 1/(m+1). -/
theorem reciprocal {m : ℕ} (large : 451 ≤ m) :
    (m+1) * (exceptions m).ncard ≤ (actual m).ncard := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 5488^m by positivity)
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ (exponential m)).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (factor large)

/-- Density one in integer form, with a threshold uniform in the profiles. -/
theorem density_one (K : ℕ) : ∃ N, ∀ m ≥ N,
    K * (exceptions m).ncard ≤ (actual m).ncard := by
  refine ⟨max 451 K,fun m hm => ?_⟩
  exact (Nat.mul_le_mul_right _ (by omega : K ≤ m+1)).trans (reciprocal (by omega))

/-- Feasible sorted profiles with infinitely many unordered solutions. -/
def infiniteProfiles (m : ℕ) : Set (Fin m → ℕ) :=
  {b | b ∈ actual m ∧ (fiber b).Infinite}

theorem partition (m : ℕ) : (actual m).ncard =
    (exceptions m).ncard + (infiniteProfiles m).ncard := by
  classical
  have finite : (actual m).Finite := by
    rw [actual_eq]
    apply Set.finite_coe_iff.mp
    exact Finite.of_injective
      (fun b : Profile m => fun i : Fin m => (⟨b.val i,(b.property.2 i).2⟩:Fin m))
      (fun _ _ h => Subtype.ext (funext fun i => congrArg (@Fin.val m) (congrFun h i)))
  have union : actual m = exceptions m ∪ infiniteProfiles m := by
    ext b
    simp only [exceptions,infiniteProfiles,Set.mem_union,Set.mem_ofPred_eq,actual_eq,Set.Infinite]
    tauto
  have disj : Disjoint (exceptions m) (infiniteProfiles m) :=
    Set.disjoint_left.mpr fun _ he hi => hi.2 he.2
  rw [union]
  rw [union] at finite
  exact Set.ncard_union_eq disj (finite.subset Set.subset_union_left)
    (finite.subset Set.subset_union_right)

/-- At least m/(m+1) of all profiles have infinitely many solutions. -/
theorem typical {m : ℕ} (large : 451 ≤ m) :
    m * (actual m).ncard ≤ (m+1) * (infiniteProfiles m).ncard := by
  have h := reciprocal large
  rw [add_mul,one_mul,partition] at h
  rw [partition,mul_add,add_mul,one_mul]
  omega

end Rays
end WordBases
