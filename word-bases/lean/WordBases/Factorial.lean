module
public import WordBases.Runs
public import WordBases.Count

/-! The complete class with pairwise distinct final one-run lengths.
A separate existence criterion for every ordered Hamming profile. -/
@[expose] public section
namespace WordBases
namespace Runs
open SequenceProofs RisingRows Finset
variable {m : ℕ}

abbrev Choices (m : ℕ) := (i : Fin m) → Fin (m-i.val)

/-- At position i append i ones to a run of a ones followed by zero.
When a=0 this simply gives i ones. -/
def realize (a : Choices m) : Fin m → ℕ :=
  lay (fun i => 2^(a i).val-1)

theorem realize_weight (a : Choices m) (i : Fin m) :
    wt (realize a i) = (a i).val + i.val := by
  rw [realize,lay_weight,wt_mersenne]

theorem realize_trail (a : Choices m) (i : Fin m) :
    trail (realize a i) = i.val := trail_at _ _

theorem realize_unit (a : Choices m) : Sharp.IsUnitFamily (realize a) := by
  rw [realize,lay_iff]
  constructor
  · intro i
    rw [wt_mersenne]
    have := (a i).isLt
    omega
  · intro i
    rw [wt_mersenne]

theorem realize_injective :
    Function.Injective (fun a : Choices m => codes (realize a)) := by
  intro a b e
  change codes (realize a) = codes (realize b) at e
  funext i
  have mem : realize a i ∈ codes (realize b) := by
    rw [← e]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨j,_,eq⟩ := mem_image.mp mem
  have same := congrArg trail eq
  rw [realize_trail,realize_trail] at same
  have := Fin.ext same
  subst j
  have w := congrArg wt eq
  rw [realize_weight,realize_weight] at w
  exact Fin.ext (by omega)

theorem normal_form {W : Fin m → ℕ} (h : Sharp.IsUnitFamily W)
    (aligned : ∀ i, trail (W i) = i.val) : ∃ a : Choices m, W = realize a := by
  choose g hg using fun i => unpack (W i)
  have e : W = lay g := by
    funext i
    have hi := hg i
    rw [aligned i] at hi
    exact hi
  obtain ⟨small,pure⟩ := (lay_iff g).mp (e ▸ h)
  let a : Choices m := fun i => ⟨wt (g i),by have := small i;omega⟩
  refine ⟨a,e.trans ?_⟩
  exact congrArg lay (show g = fun i => 2^(a i).val-1 from funext pure)

def distinct (m : ℕ) : Set (Finset ℕ) :=
  {S | ∃ W : Fin m → ℕ, Sharp.IsUnitFamily W ∧ Function.Injective (trail ∘ W) ∧
    S = codes W}

theorem distinct_eq_range (m : ℕ) :
    distinct m = Set.range (fun a : Choices m => codes (realize a)) := by
  ext S
  constructor
  · rintro ⟨W,h,inj,rfl⟩
    let j : Fin m → Fin m := fun i => ⟨trail (W i),lt_of_le_of_lt (trail_le _) (h.1 i)⟩
    have he : Function.Injective j := fun i k eq => inj (congrArg Fin.val eq)
    let e := Equiv.ofBijective j (Finite.injective_iff_bijective.mp he)
    have sorted (i : Fin m) : trail ((W ∘ e.symm) i) = i.val :=
      congrArg Fin.val (e.apply_symm_apply i)
    have u : Sharp.IsUnitFamily (W ∘ e.symm) := by
      rw [unit_iff_blocks,Large.block_permuted]
      exact ⟨fun i => h.1 _,((unit_iff_blocks W).mp h).2⟩
    obtain ⟨a,ha⟩ := normal_form u sorted
    exact ⟨a,by change codes (realize a) = _; rw [← ha,Large.codes_permuted]⟩
  · rintro ⟨a,rfl⟩
    refine ⟨realize a,realize_unit a,?_,rfl⟩
    intro i j e
    simp only [Function.comp_apply,realize_trail] at e
    exact Fin.ext e

theorem choices_card (m : ℕ) : Fintype.card (Choices m) = m.factorial := by
  simp only [Choices,Fintype.card_pi,Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => m-i)]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ',Nat.factorial_succ]
    simp only [Nat.add_sub_add_right,Nat.sub_zero,ih,mul_comm]

/-- A factorial number of unordered bases, with no length restriction. -/
theorem distinct_count (m : ℕ) : (distinct m).ncard = m.factorial := by
  rw [distinct_eq_range,Set.ncard_range_of_injective realize_injective,Nat.card_eq_fintype_card,
    choices_card]

/-- Weight and final run length together determine the aligned basis. -/
theorem profile_unique (b : Fin m → ℕ) (h : ∀ i, i.val ≤ b i ∧ b i < m) :
    ∃! W : Fin m → ℕ, Sharp.IsUnitFamily W ∧
        (∀ i, trail (W i)=i.val) ∧ ∀ i, wt (W i)=b i := by
  let a : Choices m := fun i => ⟨b i-i.val, by have := h i;omega⟩
  have w (i : Fin m) : wt (realize a i) = b i := by
    rw [realize_weight]
    exact Nat.sub_add_cancel (h i).1
  refine ⟨realize a,⟨realize_unit a,realize_trail a,w⟩,?_⟩
  rintro Y ⟨u,t,v⟩
  obtain ⟨c,rfl⟩ := normal_form u t
  have e : c = a := by
    funext i
    have p := (v i).trans (w i).symm
    rw [realize_weight,realize_weight] at p
    exact Fin.ext (by omega)
  rw [e]

private theorem assigned {W : Fin m → ℕ} (u : Sharp.IsUnitFamily W) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, (σ i).val ≤ wt (W i) := by
  have e : (Sharp.prefixMatrix W).det ≠ 0 := by
    intro z
    have h := u.2
    rw [z] at h
    norm_num at h
  rw [Matrix.det_apply'] at e
  obtain ⟨σ,_,h⟩ := exists_ne_zero_of_sum_ne_zero e
  have nz := right_ne_zero_of_mul h
  refine ⟨σ.symm,fun i => ?_⟩
  have good := (prod_ne_zero_iff.mp nz) (σ.symm i) (mem_univ _)
  rw [σ.apply_symm_apply] at good
  change (row (W i) (σ.symm i).val:ℤ) ≠ 0 at good
  by_contra bad
  exact good (by rw [row_vanish (by omega : wt (W i) < (σ.symm i).val),Nat.cast_zero])

/-- Complete existence criterion for a nondecreasing sequence of weights. -/
theorem profile_iff (b : Fin m → ℕ) (hb : Monotone b) :
    (∃ W : Fin m → ℕ, Sharp.IsUnitFamily W ∧ ∀ i, wt (W i)=b i) ↔
    ∀ i, i.val ≤ b i ∧ b i < m := by
  constructor
  · rintro ⟨W,h,w⟩ i
    obtain ⟨σ,t⟩ := assigned h
    refine ⟨?_,by rw [← w]; exact h.1 i⟩
    let j (x : Fin (i.val+1)) : Fin m := ⟨x.val,by omega⟩
    have bound (x : Fin (i.val+1)) : (σ (j x)).val ≤ b i := by
      have d := t (j x)
      rw [w] at d
      exact d.trans (hb (show j x ≤ i from Nat.le_of_lt_succ x.isLt))
    let f : Fin (i.val+1) → Fin (b i+1) := fun x => ⟨(σ (j x)).val,Nat.lt_succ_of_le (bound x)⟩
    have inj : Function.Injective f := by
      intro x y eq
      have a : j x = j y := σ.injective (Fin.ext (congrArg (@Fin.val (b i+1)) eq))
      exact Fin.ext (congrArg (@Fin.val m) a)
    have := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin,Fintype.card_fin] at this
    omega
  · intro h
    obtain ⟨W,⟨u,_,w⟩,_⟩ := profile_unique b h
    exact ⟨W,u,w⟩

end Runs
end WordBases
