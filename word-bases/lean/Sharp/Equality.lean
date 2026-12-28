module

public import Sharp.Minimum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-! The complete equality criterion, with a cofactor proof of sufficiency. -/
@[expose] public section

namespace Sharp
open Finset SequenceProofs SequenceProofs.Mirror Matrix

variable {m r : ℕ}

def prefixMatrix (X : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  sub (rows X) Fin.val

def IsUnitFamily (X : Fin m → ℕ) : Prop :=
  (∀ a, wt (X a) < m) ∧ (prefixMatrix X).det ^ 2 = 1

def removeAt (X : Fin (m+1) → ℕ) (a : Fin (m+1)) : Fin m → ℕ :=
  fun i => X (a.succAbove i)

theorem weight_range (m : ℕ) : weight (range m) = D m := by
  simp [weight, D, Nat.cast_prod]

theorem mass_prefix (X : Fin m → ℕ) :
    mass (rows X) (range m) = (D m : ℤ) * (prefixMatrix X).det^2 := by
  have he : univ.image (@Fin.val m) = range m := by
    ext i
    simp only [mem_image, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨b,hb⟩ => hb ▸ b.isLt, fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
  have h := square_mass (rows X) (@Fin.val_injective m)
  rw [he, weight_range] at h
  exact h

theorem minimum_edge (m : ℕ) : minimum (m+1) m = D (m+1) := by
  rw [minimum, Nat.add_sub_cancel, tail_step le_rfl, tail, Ico_self, sum_empty,
    add_zero, B, S_top, one_pow, mul_one, D_succ]

theorem equality_edge {X : Fin (m+1) → ℕ} (hw : ∀ a, wt (X a) ≤ m) :
    G X = minimum (m+1) m ↔ IsUnitFamily X := by
  rw [G_eq hw, mass_prefix, minimum_edge]
  have hp : 0 < (D (m+1) : ℤ) := Int.natCast_pos.mpr (D_pos _)
  constructor
  · exact fun h => ⟨fun a => Nat.lt_succ_of_le (hw a),
      mul_left_cancel₀ hp.ne' (h.trans (mul_one _).symm)⟩
  · intro h; rw [h.2,mul_one]

/-- A single diagonal update of a singular symmetric matrix. -/
private theorem diagonal_add (M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (a : Fin (m+1)) (t : ℤ) :
    (M.updateCol a ((fun i => M i a) + (fun i => if i = a then t else 0))).det =
      M.det + t * (M.submatrix a.succAbove a.succAbove).det := by
  rw [det_updateCol_add]
  have he : M.updateCol a (fun i => M i a) = M := updateCol_eq_self M a
  rw [he]
  apply congrArg (M.det + ·)
  rw [det_succ_column _ a, sum_eq_single_of_mem a (mem_univ _)]
  · have hm : (M.updateCol a fun i => if i = a then t else 0).submatrix
        a.succAbove a.succAbove = M.submatrix a.succAbove a.succAbove := by
      ext i j
      simp only [submatrix_apply, updateCol_ne (a.succAbove_ne j)]
    rw [hm, updateCol_self, ite_eq_left rfl, pow_add, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_mul]
  · intro i _ hi
    rw [updateCol_self, ite_eq_right hi, mul_zero, zero_mul]

theorem one_high {X : Fin (m+1) → ℕ} {a : Fin (m+1)}
    (hr : m ≤ r) (hx : X a = 2^r-1) (hy : ∀ b, b ≠ a → wt (X b) < m) :
    G X = (minimum (m+1) r : ℤ) * (prefixMatrix (removeAt X a)).det ^ 2 := by
  have hw : ∀ b, wt (X b) ≤ r := by
    intro b
    by_cases hb : b = a
    · rw [hb,hx,wt_mersenne]
    exact (hy b hb).le.trans hr
  let M := gram (rows X) (range m)
  have hd : M.det = 0 := by
    change mass (rows X) (range m) = 0
    rw [binet]
    apply sum_eq_zero
    intro s hs
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
    have h := card_le_card hsub
    rw [hc, card_range] at h
    omega
  have he : gram (rows X) (range (r+1)) =
      M.updateCol a ((fun i => M i a) + (fun i => if i = a then (tail r m : ℤ) else 0)) := by
    ext b c
    have hsum (u v : Fin (m+1)) : gram (rows X) (range (r+1)) u v =
        M u v + ∑ i ∈ Ico m (r+1), rows X u i * ((scale i : ℤ) * rows X v i) := by
      simp only [M, gram, of_apply]
      exact (sum_range_add_sum_Ico _ (by omega)).symm
    rw [hsum]
    by_cases hc : c = a
    · subst c
      rw [updateCol_self, Pi.add_apply]
      congr 1
      by_cases hb : b = a
      · subst b
        rw [ite_eq_left rfl, tail, Nat.cast_sum]
        apply sum_congr rfl
        intro i _
        unfold rows B S
        rw [hx]
        push_cast
        ring
      · rw [ite_eq_right hb]
        apply sum_eq_zero
        intro i hi
        unfold rows
        rw [row_vanish ((hy b hb).trans_le (mem_Ico.mp hi).1), Nat.cast_zero, zero_mul]
    · rw [updateCol_ne hc]
      apply add_eq_left.mpr
      apply sum_eq_zero
      intro i hi
      unfold rows
      rw [row_vanish ((hy c hc).trans_le (mem_Ico.mp hi).1), Nat.cast_zero, mul_zero, mul_zero]
  have ht : M.submatrix a.succAbove a.succAbove = gram (rows (removeAt X a)) (range m) := by
    ext b c
    rfl
  rw [G_eq hw, mass, he, diagonal_add, hd, zero_add, ht]
  change (tail r m : ℤ) * mass (rows (removeAt X a)) (range m) = _
  rw [mass_prefix, minimum, Nat.add_sub_cancel, Nat.cast_mul]
  ring

theorem equality_above {k : ℕ} {X : Fin (k+2) → ℕ} (hw : MaxWeight X r) (hr : k+2 ≤ r) :
    G X = minimum (k+2) r ↔ ∃ a, X a = 2^r-1 ∧ IsUnitFamily (removeAt X a) := by
  constructor
  · intro he
    obtain ⟨a,ha⟩ := hw.2
    obtain ⟨f,q,P,hd⟩ := optimal_pivot hw (by omega) he
    have hx := optimal_last hw hr he P hd ha
    have hy := optimal_others hw hr he P hd ha
    refine ⟨a,hx,(fun i => Nat.lt_succ_of_le (hy _ (a.succAbove_ne i))),?_⟩
    have hg := one_high (X:=X) (a:=a) (m:=k+1) (by omega) hx
      (fun b hb => Nat.lt_succ_of_le (hy b hb))
    have hp : 0 < (minimum (k+2) r : ℤ) := Int.natCast_pos.mpr (minimum_pos (by omega))
    exact mul_left_cancel₀ hp.ne' (hg.symm.trans (he.trans (mul_one _).symm))
  · rintro ⟨a,hx,hunit⟩
    have hy : ∀ b, b ≠ a → wt (X b) < k+1 := by
      intro b hb
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hb
      exact hunit.1 i
    rw [one_high (by omega) hx hy, hunit.2, mul_one]

end Sharp
