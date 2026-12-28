module

public import SequenceProofs.Inversion
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Rev

/-!
# Counting permutations by strict excedance set

At width w we use permutations of Fin (w+1). A bit at position i
stands for the position w-i in one-based notation. The last position
can never be an excedance. Reversing the order of the labels converts
excedances to drops. A bijection inserting a new minimum then counts
permutations whose drops are confined to a given mask.
-/

@[expose] public section

open Finset

namespace SequenceProofs

open Equiv

/-- Bit i records a strict excedance at one-based position (w+1)-(i+1). -/
def excedances {w : ℕ} (p : Perm (Fin (w+1))) : Finset ℕ :=
  (univ.filter (fun i : Fin w => i.succ.rev < p i.succ.rev)).image Fin.val

/-- Exact excedance count at a fixed width. -/
def countAt (w : ℕ) (s : Finset ℕ) : ℕ :=
  #{p : Perm (Fin (w+1)) | excedances p = s}

/-- The permutation definition of OEIS A329369. -/
def a329369 (n : ℕ) : ℕ := countAt n.size (support n)

/-- Bit i records a strict drop at zero-based position i+1. -/
def drops {w : ℕ} (p : Perm (Fin (w+1))) : Finset ℕ :=
  (univ.filter (fun i : Fin w => p i.succ < i.succ)).image Fin.val

theorem drops_reverse {w : ℕ} (p : Perm (Fin (w+1))) :
    drops (Fin.revPerm.permCongr p) = excedances p := by
  simp only [drops, excedances, permCongr_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    Fin.rev_lt_iff]

theorem drops_subset_iff {w : ℕ} {s : Finset ℕ} {p : Perm (Fin (w+1))} :
    drops p ⊆ s ↔ ∀ i : Fin w, p i.succ < i.succ → i.val ∈ s := by
  simp [drops, image_subset_iff]

/-- Insert a new minimum. Its preimage is j. The old permutation is kept
on the other slots, with both input and output labels increased by one. -/
def insertMin {m : ℕ} : Fin (m+1) × Perm (Fin m) ≃ Perm (Fin (m+1)) :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.inv _)).trans
    Perm.decomposeFin.symm).trans (Equiv.inv _)

theorem insertMin_apply {m : ℕ} (j : Fin (m+1)) (p : Perm (Fin m)) (i : Fin m) :
    insertMin (j,p) i.succ = if i.succ = j then 0 else (p i).succ := by
  change (Perm.decomposeFin.symm (j,p.symm)).symm i.succ = _
  rw [Equiv.symm_apply_eq]
  split
  · rename_i h
    rw [Perm.decomposeFin_symm_apply_zero, h]
  · rename_i h
    rw [Perm.decomposeFin_symm_apply_succ, p.symm_apply_apply,
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h]

/-- At slot 0 the new minimum is fixed. At all other slots it makes a drop. -/
theorem drops_insertMin {w : ℕ} (n : ℕ) (j : Fin (w+2)) (p : Perm (Fin (w+1))) :
    drops (insertMin (j,p)) ⊆ support n ↔
    (j = 0 ∨ j.val - 1 ∈ support n) ∧ drops p ⊆ support (n/2) := by
  rw [drops_subset_iff, drops_subset_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · cases j using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j =>
        right
        simpa using h j (by simp [insertMin_apply])
    · intro i hi
      have hd : insertMin (j,p) i.succ.succ < i.succ.succ := by
        rw [insertMin_apply]
        split
        · exact Fin.succ_pos _
        · exact Fin.succ_lt_succ_iff.mpr hi
      simpa [Nat.testBit_add_one] using h i.succ hd
  · rintro ⟨hj,hp⟩ i hi
    rw [insertMin_apply] at hi
    split at hi
    · rename_i he
      subst j
      simpa using hj
    · have hi' := Fin.succ_lt_succ_iff.mp hi
      cases i using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hi').elim
      | succ i => simpa [Nat.testBit_add_one] using hp i hi'

/-- Count permutations avoiding a drop outside the allowed positions. -/
def allowed (w : ℕ) (s : Finset ℕ) : ℕ :=
  #{p : Perm (Fin (w+1)) | drops p ⊆ s}

theorem slot_count {w n : ℕ} (hn : n < 2 ^ (w+1)) :
    (∑ j : Fin (w+2), if j = 0 ∨ j.val - 1 ∈ support n then 1 else 0 : ℕ) =
      1 + wt n := by
  rw [Fin.sum_univ_succ]
  simp only [true_or, ite_true, Fin.succ_ne_zero, false_or, Fin.val_succ, Nat.add_sub_cancel]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ support n then (1:ℕ) else 0),
    ← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (support_subset hn)]
  rfl

theorem allowed_step {w n : ℕ} (hn : n < 2 ^ (w+1)) :
    allowed (w+1) (support n) = (1 + wt n) * allowed w (support (n/2)) := by
  unfold allowed
  rw [card_filter, ← insertMin.sum_comp, Fintype.sum_prod_type, ← slot_count hn, sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases h : j = 0 ∨ j.val - 1 ∈ support n
  · simp only [drops_insertMin, h, true_and, ite_true, one_mul, card_filter]
  · simp only [drops_insertMin, h, false_and, ite_false, zero_mul, sum_const_zero]

theorem allowed_eq {w n : ℕ} (hn : n < 2 ^ w) :
    allowed w (support n) = a284005 n := by
  induction w generalizing n with
  | zero =>
    have hn' : n = 0 := by simpa using hn
    simp [hn', allowed, drops]
  | succ w ih =>
    rw [allowed_step hn, a284005_step n, ih]
    rw [pow_succ] at hn
    omega

theorem countAt_drops (w : ℕ) (s : Finset ℕ) :
    countAt w s = #{p : Perm (Fin (w+1)) | drops p = s} := by
  unfold countAt
  rw [card_filter, card_filter]
  exact Fintype.sum_equiv Fin.revPerm.permCongr _ _ (fun p => by rw [drops_reverse])

theorem encode_lt {s : Finset ℕ} {w : ℕ} (hs : s ⊆ range w) : encode s < 2 ^ w := by
  have eq : encode (range w) + 1 = 2 ^ w := by
    clear hs
    unfold encode
    induction w with
    | zero => simp
    | succ w ih =>
      rw [sum_range_succ, pow_succ]
      omega
  have := encode_mono hs
  omega

theorem allowed_eq_prefix {s : Finset ℕ} {w : ℕ} (hs : s ⊆ range w) :
    (allowed w s : ℤ) = prefixProd w s 1 := by
  have h := encode_lt hs
  simpa only [support_encode] using
    (congrArg (fun k : ℕ => (k : ℤ)) (allowed_eq h)).trans (prefixProd_one h).symm

/-- The bridge from an alternating polynomial sum to a literal finite cardinality. -/
theorem exactPoly_one {s : Finset ℕ} {w : ℕ} (hs : s ⊆ range w) :
    exactPoly w s 1 = countAt w s := by
  rw [countAt_drops, ← invert_count]
  exact invert_congr fun _ ht => (allowed_eq_prefix (ht.trans hs)).symm

theorem exactPoly_one_support {n w : ℕ} (h : n < 2 ^ w) :
    exactPoly w (support n) 1 = a329369 n := by
  have hs := support_subset (Nat.lt_size_self n)
  rw [exactPoly_pad_many hs (Nat.size_le.mpr h), one_pow, one_mul, exactPoly_one hs]
  rfl

/-- The count does not depend on how many leading zeros are used. -/
theorem width_independent {n w : ℕ} (h : n < 2 ^ w) :
    countAt w (support n) = a329369 n := by
  exact Int.ofNat_inj.mp ((exactPoly_one (support_subset h)).symm.trans
    (exactPoly_one_support h))

end SequenceProofs
