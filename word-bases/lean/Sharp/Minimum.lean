module

public import Sharp.Exceptional

/-! A sharp universal lower bound for nonsingular principal minors. -/
@[expose] public section

namespace Sharp
open Finset SequenceProofs SequenceProofs.Mirror Matrix

variable {k r j : ℕ} {X : Fin (k+2) → ℕ}
         {f : Fin (k+2) → ℕ} {q : Fin (k+2)}

theorem pivot_lower (P : Pivot (rows X) r j f q) (hw : MaxWeight X r) :
    (D k : ℤ)*H r j ≤ G X := by
  obtain ⟨hu,a,ha⟩ := hw
  rw [G_eq hu]
  apply le_trans _ (P.lower (top_pos ha) (normalized ha))
  exact le_mul_of_one_le_right (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    (Int.add_one_le_iff.mpr (sq_pos_of_ne_zero P.nz))

theorem pivot_strict (P : Pivot (rows X) r j f q) (hw : MaxWeight X r)
    (hg : 0 < G X) (h : k < j) : (minimum (k+2) r : ℤ) < G X := by
  by_cases hr : 3 ≤ r
  · rw [minimum_eq, Nat.cast_mul]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (Int.ofNat_lt.mpr (cost_lt h P.below hr)) (Int.natCast_pos.mpr (D_pos _)))
      (pivot_lower P hw)
  have hlt := P.below
  have ek : k = 0 := by omega
  have ej : j = 1 := by omega
  have er : r = 2 := by omega
  subst k j r
  rw [show minimum 2 2 = 30 by decide]
  exact exceptional hw.1 hg P

/-- Every positive Gram determinant at the prescribed maximum weight is at
least the factorial product times the Stirling tail. -/
theorem sharp_bound (hw : MaxWeight X r) (hg : 0 < G X) :
    (minimum (k+2) r : ℤ) ≤ G X := by
  obtain ⟨a,ha⟩ := hw.2
  obtain ⟨j,f,q,P⟩ := pivot_exists (top_pos ha) (by rwa [← G_eq hw.1])
  rcases P.bound.eq_or_lt with he|hlt
  · subst j
    rw [minimum_eq, Nat.cast_mul]
    exact pivot_lower P hw
  exact (pivot_strict P hw hg hlt).le

theorem optimal_pivot (hw : MaxWeight X r) (hr : k+1 ≤ r)
    (he : G X = minimum (k+2) r) :
    ∃ f q, Pivot (rows X) r k f q ∧ (sub (rows X) f).det^2 = 1 := by
  obtain ⟨a,ha⟩ := hw.2
  have hp : 0 < (minimum (k+2) r : ℤ) :=
    Int.natCast_pos.mpr (minimum_pos (by omega))
  have hg : 0 < G X := he.symm ▸ hp
  obtain ⟨j,f,q,P⟩ := pivot_exists (top_pos ha) (by rwa [← G_eq hw.1])
  have hkj : k = j := P.bound.eq_or_lt.resolve_right
    (fun h => (pivot_strict P hw hg h).ne he.symm)
  subst j
  refine ⟨f,q,P,le_antisymm ?_ (Int.add_one_le_iff.mpr (sq_pos_of_ne_zero P.nz))⟩
  have h := P.lower (top_pos ha) (normalized ha)
  rw [← G_eq hw.1, he] at h
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  simpa only [minimum_eq, Nat.cast_mul] using h

theorem optimal_last (hw : MaxWeight X r) (hr : k+2 ≤ r)
    (he : G X = minimum (k+2) r) (P : Pivot (rows X) r k f q)
    (hd : (sub (rows X) f).det^2 = 1) {a : Fin (k+2)} (ha : wt (X a) = r) :
    X a = 2^r-1 := by
  by_contra hx
  let i := r-1
  have hi : k < i := by unfold i; omega
  have hir : i < r := by unfold i; omega
  have ht := top_pos ha
  have hn := normalized_strict ha hx hir
  have hv : (S r i : ℤ)^2 * (sub (rows X) f).det^2 <
      (sub (rows X) (change f q i)).det^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (rows X a r))
    calc
      _ = (rows X a r * S r i)^2 * (sub (rows X) f).det^2 := by ring
      _ < (rows X a i)^2 * (sub (rows X) f).det^2 :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hn (mul_nonneg ht.le (Int.natCast_nonneg _))
          (by decide : (2:ℕ) ≠ 0)) (sq_pos_of_ne_zero P.nz)
      _ = ((sub (rows X) f).det * rows X a i)^2 := by ring
      _ = _ := by rw [P.tail_relation hi hir.le, mul_pow]
  have hp : lowerTerm k r k i (sub (rows X) f).det <
      mass (rows X) (insert i (front f r)) := by
    rw [P.change_mass hi, lowerTerm, B]
    push_cast
    calc
      _ = ((D k : ℤ)*scale k*scale i) * ((S r i : ℤ)^2 * (sub (rows X) f).det^2) := by ring
      _ < _ := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (mul_le_mul_of_nonneg_right P.front_weight (Int.natCast_nonneg _)) hv
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_pos (weight_pos _) (Int.natCast_pos.mpr (scale_pos _)))
  have hs : (∑ t ∈ Ico (k+1) (r+1), lowerTerm k r k t (sub (rows X) f).det) <
      ∑ t ∈ Ico (k+1) (r+1), mass (rows X) (insert t (front f r)) := by
    apply sum_lt_sum
    · exact fun t h => P.term_ge ht (mem_Ico.mp h).1
        (Nat.le_of_lt_succ (mem_Ico.mp h).2) (normalized ha t)
    exact ⟨i,mem_Ico.mpr ⟨hi,Nat.lt_succ_of_le hir.le⟩,hp⟩
  have hm := hs.trans_le P.mass_ge
  rw [← G_eq hw.1, he, minimum_eq] at hm
  simp only [lowerTerm, hd, mul_one, H, tail, Nat.cast_mul, Nat.cast_sum,
    mul_sum, mul_assoc] at hm
  exact lt_irrefl _ hm

theorem optimal_others (hw : MaxWeight X r) (hr : k+2 ≤ r)
    (he : G X = minimum (k+2) r) (P : Pivot (rows X) r k f q)
    (hd : (sub (rows X) f).det^2 = 1) {a : Fin (k+2)} (ha : wt (X a) = r) :
    ∀ b, b ≠ a → wt (X b) ≤ k := by
  have hx := optimal_last hw hr he P hd ha
  have hg : 0 < G X := by
    rw [he]
    exact Int.natCast_pos.mpr (minimum_pos (by omega))
  intro b hba
  have hb : wt (X b) < r := lt_of_le_of_ne (hw.1 b) fun hb =>
    hba (rows_injective hg ((optimal_last hw hr he P hd hb).trans hx.symm))
  have hz := P.tail_relation (Nat.lt_succ_self k) (by omega) b
  unfold rows at hz
  rw [row_vanish hb, Nat.cast_zero, zero_mul] at hz
  have he0 := Int.ofNat_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left P.nz)
  by_contra! hi
  exact ((RowShape.row_pos_iff _ _).mpr hi).ne' he0

end Sharp
