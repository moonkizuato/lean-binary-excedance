module

public import Sharp.Pivots

/-! Lower bounds from an entire interval of minors forced by a pivot. -/
@[expose] public section

namespace Sharp
open Finset SequenceProofs SequenceProofs.Mirror

variable {k r j : ℕ} {A : Family (k+2)} {f : Fin (k+2) → ℕ} {q : Fin (k+2)}

def front {n : ℕ} (f : Fin n → ℕ) (r : ℕ) := (univ.image f).erase r

theorem Pivot.front_card (P : Pivot A r j f q) : (front f r).card = k+1 := by
  have ht : r ∈ univ.image f := mem_image.mpr ⟨q, mem_univ _, P.top⟩
  unfold front
  rw [card_erase_of_mem ht, card_image_of_injective _ (sub_inj P.nz), card_univ,
    Fintype.card_fin, Nat.succ_sub_one]

theorem Pivot.front_le (P : Pivot A r j f q) {i : ℕ} (h : i ∈ front f r) : i ≤ j := by
  obtain ⟨hne,hf⟩ := mem_erase.mp h
  obtain ⟨p,_,rfl⟩ := mem_image.mp hf
  exact P.max f p q P.le P.top P.nz (fun he => hne (he ▸ P.top))

theorem Pivot.bound (P : Pivot A r j f q) : k ≤ j := by
  have hs : front f r ⊆ range (j+1) := fun _ h => mem_range_succ_iff.mpr (P.front_le h)
  have hc := card_le_card hs
  rw [P.front_card, card_range] at hc
  exact Nat.le_of_succ_le_succ hc

theorem Pivot.front_eq (P : Pivot A r j f q) (h : j = k) : front f r = range (k+1) := by
  subst j
  apply eq_of_subset_of_card_le
  · exact fun _ hi => mem_range_succ_iff.mpr (P.front_le hi)
  rw [P.front_card, card_range]

theorem Pivot.front_weight (P : Pivot A r j f q) :
    (D k : ℤ) * scale j ≤ weight (front f r) := by
  obtain ⟨p,_,hp⟩ := P.hit
  have hj : j ∈ front f r := mem_erase.mpr ⟨P.below.ne,mem_image.mpr ⟨p,mem_univ _,hp⟩⟩
  have hc : ((front f r).erase j).card = k := by
    rw [card_erase_of_mem hj, P.front_card, Nat.succ_sub_one]
  calc
    _ ≤ weight ((front f r).erase j) * scale j :=
      mul_le_mul_of_nonneg_right (weight_ge hc) (Int.natCast_nonneg _)
    _ = _ := prod_erase_mul _ _ hj

theorem Pivot.change_image (P : Pivot A r j f q) (i : ℕ) :
    univ.image (change f q i) = insert i (front f r) := by
  ext u
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    by_cases he : p = q
    · subst p; simp
    rw [change_ne he]
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun hz => he (sub_inj P.nz (hz.trans P.top.symm)),mem_image_of_mem f (mem_univ _)⟩)
  · intro h
    rcases mem_insert.mp h with he|hu
    · exact mem_image.mpr ⟨q,mem_univ _,(change_self f q i).trans he.symm⟩
    obtain ⟨hne,hf⟩ := mem_erase.mp hu
    obtain ⟨p,_,rfl⟩ := mem_image.mp hf
    have hp : p ≠ q := fun e => hne (e ▸ P.top)
    exact mem_image.mpr ⟨p,mem_univ _,change_ne hp _ _⟩

theorem Pivot.change_mass (P : Pivot A r j f q) {i : ℕ} (hi : j < i) :
    mass A (insert i (front f r)) =
    weight (front f r) * scale i * (sub A (change f q i)).det^2 := by
  have hn : i ∉ front f r := fun he => hi.not_ge (P.front_le he)
  have hinj : Function.Injective (change f q i) := by
    have hcard : (univ.image (change f q i)).card = (univ : Finset (Fin (k+2))).card := by
      rw [P.change_image i, card_insert_of_notMem hn, P.front_card, card_univ, Fintype.card_fin]
    intro a b hab
    exact (card_image_iff.mp hcard) (mem_univ a) (mem_univ b) hab
  have he := square_mass A hinj
  rw [P.change_image, weight, prod_insert hn, mul_comm (scale i : ℤ)] at he
  exact he

theorem Pivot.mass_ge (P : Pivot A r j f q) :
    (∑ i ∈ Ico (j+1) (r+1), mass A (insert i (front f r))) ≤ mass A (range (r+1)) := by
  have hn : ∀ i ∈ Ico (j+1) (r+1), i ∉ front f r :=
    fun _ h he => (Nat.not_le_of_lt (mem_Ico.mp h).1) (P.front_le he)
  have he : Set.InjOn (fun i => insert i (front f r)) ↑(Ico (j+1) (r+1)) := by
    intro i hi t _ ht
    change insert i (front f r) = insert t (front f r) at ht
    have hu : i ∈ insert t (front f r) := by rw [← ht]; exact mem_insert_self _ _
    exact (mem_insert.mp hu).resolve_right (hn i hi)
  rw [binet A (range (r+1)), ← sum_image he (f:=mass A)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mass_nonneg _ _)
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  apply mem_powersetCard.mpr
  constructor
  · intro b hb
    rcases mem_insert.mp hb with e|h
    · subst b; exact mem_range.mpr (mem_Ico.mp hi).2
    exact mem_range_succ_iff.mpr ((P.front_le h).trans P.below.le)
  · rw [card_insert_of_notMem (hn _ hi), P.front_card]

theorem Pivot.value_sq (P : Pivot A r j f q) {a : Fin (k+2)} (ha : 0 < A a r)
    {i : ℕ} (hi : j < i) (hir : i ≤ r) (h : A a r * S r i ≤ A a i) :
    (S r i : ℤ)^2 * (sub A f).det^2 ≤ (sub A (change f q i)).det^2 := by
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  calc
    _ = (A a r * S r i)^2 * (sub A f).det^2 := by ring
    _ ≤ (A a i)^2 * (sub A f).det^2 :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg ha.le (Int.natCast_nonneg _)) h 2) (sq_nonneg _)
    _ = ((sub A f).det * A a i)^2 := by ring
    _ = _ := by rw [P.tail_relation hi hir, mul_pow]

def lowerTerm (k r j i : ℕ) (m : ℤ) : ℤ :=
  (D k : ℤ) * scale j * B r i * m^2

theorem Pivot.term_ge (P : Pivot A r j f q) {a : Fin (k+2)} (ha : 0 < A a r)
    {i : ℕ} (hi : j < i) (hir : i ≤ r) (h : A a r * S r i ≤ A a i) :
    lowerTerm k r j i (sub A f).det ≤ mass A (insert i (front f r)) := by
  rw [P.change_mass hi, lowerTerm, B]
  push_cast
  calc
    _ = ((D k : ℤ)*scale j*scale i) * ((S r i : ℤ)^2 * (sub A f).det^2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right P.front_weight (Int.natCast_nonneg _))
      (P.value_sq ha hi hir h) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (weight_pos _).le (Int.natCast_nonneg _))

theorem Pivot.lower (P : Pivot A r j f q) {a : Fin (k+2)} (ha : 0 < A a r)
    (h : ∀ i, A a r * S r i ≤ A a i) :
    (D k : ℤ)*H r j*(sub A f).det^2 ≤ mass A (range (r+1)) := by
  refine le_trans ?_ P.mass_ge
  calc
    _ = ∑ i ∈ Ico (j+1) (r+1), lowerTerm k r j i (sub A f).det := by
      simp only [lowerTerm, H, tail, Nat.cast_mul, Nat.cast_sum, mul_sum, sum_mul, mul_assoc]
    _ ≤ _ := sum_le_sum fun i hi => P.term_ge ha (mem_Ico.mp hi).1
      (Nat.le_of_lt_succ (mem_Ico.mp hi).2) (h i)

end Sharp
