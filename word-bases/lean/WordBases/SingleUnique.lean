module
public import WordBases.FlatPieces

/-! Exactly which relative profiles have a single solution when every
word is allowed at most one zero? The answer is independent of offset. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs Runs Multiplicity Finset
variable {m n : ℕ} {c : Fin n → ℕ}

def allocation (c : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (a : ∀ i, c i<n) : Choices n :=
  fun i => ⟨c (σ i)-i.val,by have := a (σ i);omega⟩

theorem allocation_mem (c : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (a : ∀ i, c i<n) (ok : ∀ i, i.val≤c (σ i)) :
    codes (realize (allocation c σ a)) ∈ single 0 c := by
  let v := allocation c σ a
  let W := realize v
  have u := ((unit_iff_blocks W).mp (realize_unit v)).2
  refine ⟨⟨W ∘ σ.symm,?_,?_,(Large.codes_permuted W σ.symm).symm⟩,?_⟩
  · have eq : Tiles.diagonal 0 (W ∘ σ.symm) = blockMatrix (W ∘ σ.symm) := by
      ext i j
      simp [Tiles.diagonal,blockMatrix]
    rw [eq,Large.block_permuted,u]
  · intro i
    change wt (realize v (σ.symm i))=_
    rw [realize_weight,raised,zero_add]
    exact (Nat.sub_add_cancel (ok (σ.symm i))).trans (congrArg c (σ.apply_symm_apply i))
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact letter_small (v i).val i.val

theorem single_nonempty (m : ℕ) (a : ∀ i, i.val≤c i ∧ c i<n) :
    (single m c).Nonempty := by
  induction m with
  | zero =>
    exact ⟨_,allocation_mem c (Equiv.refl _) (fun i => (a i).2) (fun i => (a i).1)⟩
  | succ m ih =>
    obtain ⟨S,h⟩ := ih
    exact ⟨up S,single_lift (fun i => (a i).2) m ⟨S,h,rfl⟩⟩

private theorem descend_unique (a : ∀ i, c i<n) (u : (single m c).Subsingleton) :
    (single 0 c).Subsingleton := by
  induction m with
  | zero => exact u
  | succ m ih =>
    refine ih ?_
    intro S hs T ht
    apply up_injective
    exact u (single_lift a m ⟨S,hs,rfl⟩) (single_lift a m ⟨T,ht,rfl⟩)

theorem flat_of_single (a : ∀ i, i.val≤c i ∧ c i<n) (u : (single m c).Subsingleton) :
    Flat c := by
  intro i j le hi
  let σ := Equiv.swap i j
  have ok (t : Fin n) : t.val≤c (σ t) := by
    by_cases p : t=i
    · rw [p,show σ i=j from Equiv.swap_apply_left _ _]
      exact (show i.val≤j.val from le).trans (a j).1
    by_cases q : t=j
    · rw [q,show σ j=i from Equiv.swap_apply_right _ _]
      exact hi
    rw [show σ t=t from Equiv.swap_apply_of_ne_of_ne p q]
    exact (a t).1
  have b := fun i => (a i).2
  have one := descend_unique b u
  have h := one (allocation_mem c σ b ok)
    (allocation_mem c (Equiv.refl _) b (fun t => (a t).1))
  have e := congrArg (fun v : Choices n => (v i).val) (realize_injective h)
  change c (σ i)-i.val=c i-i.val at e
  rw [show σ i=j from Equiv.swap_apply_left _ _] at e
  have t := (a i).1
  have s := (a j).1
  omega

/-- The singleton criterion is valid at every offset, with internal cuts
allowed. An admissible sorted list in particular satisfies the bounds. -/
theorem single_unique_iff (m : ℕ) (a : ∀ i, i.val≤c i ∧ c i<n) :
    (single m c).ncard=1 ↔ Flat c := by
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨S,h⟩
    exact flat_of_single a (m:=m) (by rw [h]; exact Set.subsingleton_singleton)
  · intro f
    obtain ⟨S,h⟩ := single_nonempty m a
    exact ⟨S,(flat_subsingleton m a f).eq_singleton_of_mem h⟩

theorem single_unique_all (m q : ℕ) (a : ∀ i, i.val≤c i ∧ c i<n) :
    (single m c).ncard=1 ↔ (single q c).ncard=1 := by
  rw [single_unique_iff m a,single_unique_iff q a]

end WordBases.Pieces.WindowPoly
