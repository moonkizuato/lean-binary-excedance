module
public import WordBases.TwinSlices

/-! First-cut counting for any prime number of solutions. The head and
the suffix use their actual offsets. No stability is assumed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {n p m : ℕ}

def exactLists (p m n : ℕ) := {c ∈ Profiles.allowed n | (single m c).ncard=p}

def primeHeads (p m n : ℕ) := {c ∈ exactLists p m n | Whole c}

def primeSlice (p m n k : ℕ) := {c ∈ exactLists p m n | FirstCut c k}

theorem exact_finite (p m n : ℕ) : (exactLists p m n).Finite :=
  (allowed_finite n).subset fun _ h => h.1

theorem primeHeads_finite (p m n : ℕ) : (primeHeads p m n).Finite :=
  (exact_finite p m n).subset fun _ h => h.1

theorem prime_factors {a b : ℕ} (hp : Nat.Prime p) (eq : a*b=p) :
    (a=1 ∧ b=p) ∨ (a=p ∧ b=1) := by
  have d : a ∣ p := ⟨b,eq.symm⟩
  rcases (Nat.dvd_prime hp).mp d with h|h
  · exact Or.inl ⟨h,by simpa [h] using eq⟩
  rw [h] at eq
  exact Or.inr ⟨h,Nat.mul_left_cancel hp.pos (eq.trans (mul_one p).symm)⟩

private def choices (p m r s : ℕ) :=
  (firstHeads (r+1) 1 ×ˢ exactLists p (m+(r+1)) s) ∪
  (primeHeads p m (r+1) ×ˢ uniqueLists 0 s)

private theorem split_prime (hp : Nat.Prime p) (m r s : ℕ) :
    primeSlice p m (r+1+s) r = combineLists '' choices p m r s := by
  ext c
  constructor
  · rintro ⟨⟨ok,t⟩,h⟩
    have cut (i : Fin (r+1+s)) (le : i.val<r+1) : c i<r+1 := by
      let j : Fin (r+1+s) := ⟨r,by omega⟩
      have u := h.1 j rfl
      have w := ok.1 (show i ≤ j from Fin.le_def.mpr (by change i.val≤r;omega))
      omega
    obtain ⟨A,oa,B,ob,rfl⟩ := split_lists ok cut
    have g := (first_join oa).mp h
    refine ⟨(A,B),?_,rfl⟩
    rw [single_product m (fun i => (oa.2 i).2)] at t
    rcases prime_factors hp t with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inl ⟨⟨oa,g,(single_unique_all m 0 oa.2).mp x⟩,ob,y⟩
    exact Or.inr ⟨⟨⟨oa,x⟩,g⟩,by rwa [Profiles.actual_eq],(single_unique_all _ 0 ob.2).mp y⟩
  rintro ⟨⟨A,B⟩,u,rfl⟩
  change joinLists A B ∈ _
  rcases u with ⟨⟨oa,g,x⟩,ob,y⟩|⟨⟨⟨oa,x⟩,g⟩,ob,y⟩
  · refine ⟨⟨join_allowed oa ob,?_⟩,(first_join oa).mpr g⟩
    rw [single_product _ (fun i => (oa.2 i).2),(single_unique_all 0 m oa.2).mp x,one_mul,y]
  rw [Profiles.actual_eq] at ob
  refine ⟨⟨join_allowed oa ob,?_⟩,(first_join oa).mpr g⟩
  rw [single_product _ (fun i => (oa.2 i).2),x,(single_unique_all 0 _ ob.2).mp y,mul_one]

theorem prime_slice_card (hp : Nat.Prime p) (m n r s : ℕ) (e : r+1+s=n) :
    (primeSlice p m n r).ncard = (exactLists p (m+(r+1)) s).ncard +
      (primeHeads p m (r+1)).ncard * (uniqueLists 0 s).ncard := by
  subst n
  have dis : Disjoint (firstHeads (r+1) 1 ×ˢ exactLists p (m+(r+1)) s)
      (primeHeads p m (r+1) ×ˢ uniqueLists 0 s) := by
    rw [Set.disjoint_left]
    rintro ⟨A,_⟩ ⟨⟨a,_,x⟩,_⟩ ⟨⟨⟨_,y⟩,_⟩,_⟩
    have := (single_unique_all 0 m a.2).mp x
    exact hp.ne_one (y.symm.trans this)
  rw [split_prime hp,combine_injective.injOn.ncard_image,choices,
    Set.ncard_union_eq dis ((firstHeads_finite _ _).prod (exact_finite _ _ _))
      ((primeHeads_finite _ _ _).prod (uniqueLists_finite _ _)),
    Set.ncard_prod,Set.ncard_prod,flat_head,Set.ncard_singleton,one_mul]

private abbrev PrimeByFirst (p m n : ℕ) := (k : Fin n) × ↥(primeSlice p m n k.val)

private def forgetCut (item : PrimeByFirst p m n) : ↥(exactLists p m n) :=
  ⟨item.2.val,item.2.property.1⟩

private theorem forgetCut_injective : Function.Injective (forgetCut (p:=p) (m:=m) (n:=n)) := by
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

private theorem forgetCut_surjective : Function.Surjective (forgetCut (p:=p) (m:=m) (n:=n+1)) := by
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

theorem first_cut_exists {c : Fin (n+1) → ℕ} (ok : c ∈ Profiles.allowed (n+1)) :
    ∃ i : Fin (n+1), FirstCut c i.val := by
  let a : ↥(exactLists (single 0 c).ncard 0 (n+1)) := ⟨c,ok,rfl⟩
  obtain ⟨⟨i,⟨b,h⟩⟩,e⟩ := forgetCut_surjective a
  have eq : b=c := congrArg Subtype.val e
  exact ⟨i,eq ▸ h.2⟩

/-- In this first-cut partition the multiplicity need not be prime. -/
theorem exact_by_first (p m n : ℕ) :
    (exactLists p m (n+1)).ncard =
      ∑ k ∈ range (n+1), (primeSlice p m (n+1) k).ncard := by
  have h : (exactLists p m (n+1)).ncard =
      ∑ k : Fin (n+1), (primeSlice p m (n+1) k.val).ncard := by
    let finite (k : Fin (n+1)) : Finite ↥(primeSlice p m (n+1) k.val) :=
      Set.finite_coe_iff.mpr ((exact_finite p m (n+1)).subset (fun _ g => g.1))
    let e := Equiv.ofBijective (forgetCut (p:=p) (m:=m) (n:=n+1))
      ⟨forgetCut_injective,forgetCut_surjective⟩
    change Nat.card ↥(exactLists p m (n+1)) =
      ∑ k : Fin (n+1), Nat.card ↥(primeSlice p m (n+1) k.val)
    rw [← Nat.card_congr e]
    exact Nat.card_sigma
  rw [h,Fin.sum_univ_eq_sum_range (fun k => (primeSlice p m (n+1) k).ncard)]

theorem prime_sum (hp : Nat.Prime p) (m n : ℕ) :
    (exactLists p m (n+1)).ncard =
      ∑ k ∈ range (n+1), ((exactLists p (m+(k+1)) (n-k)).ncard +
        (primeHeads p m (k+1)).ncard*(uniqueLists 0 (n-k)).ncard) := by
  rw [exact_by_first]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  exact prime_slice_card hp m (n+1) k (n-k) (by omega)

end WordBases.Pieces.WindowPoly
