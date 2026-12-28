module

public import SequenceProofs.WordAction

/-!
# Generalized rows in reverse order

The starting rising factorial is an eigenvector of delta. This gives
the two-term leading-bit recurrence, independent of the coefficient
recursion in the OEIS. Comparing the two establishes the bridge to d.
-/

@[expose] public section

open Finset

namespace SequenceProofs

namespace RowPoly

open Polynomial

theorem wt_low {n : ℕ} (hn : 0 < n) : wt n = wt (low n)+1 := by
  have ht : support (low n) ⊆ range (Nat.log 2 n) := support_subset (low_lt hn)
  rw [wt, support_decomp hn, ← low, card_insert_of_notMem (notMem_mono ht notMem_range_self)]
  rfl

theorem U_top {n : ℕ} (hn : 0 < n) (k : ℕ) :
    U n k = C ((k+1 : ℤ)^gap n) * U (low n) (k+1) -
      C ((k : ℤ)^(gap n + 1)) * U (low n) k := by
  have hl : low n < 2 ^ Nat.log 2 n := low_lt hn
  have h := act_append 1 (Nat.log 2 n) 1 (low n) hl (rising k)
  rw [add_comm 1, mul_one, show 2^Nat.log 2 n + low n = n from low_decomp hn] at h
  have hone : act 1 1 (rising k) = X * rising k := by simp [act]
  rw [U, size_of_pos hn, h, hone, X_rising, act_sub, act_mul, act_padded hl,
    act_padded hl, Nat.cast_succ, pow_succ', map_mul, mul_assoc]
  rfl

theorem rising_coeff (k j : ℕ) :
    (rising k).coeff j = Nat.stirlingFirst k j := by
  induction k generalizing j with
  | zero =>
    cases j <;> simp [Polynomial.coeff_one]
  | succ k ih =>
    rw [rising_succ, add_mul, coeff_add, coeff_C_mul]
    cases j with
    | zero =>
      rw [coeff_X_mul_zero, ih]
      cases k <;> simp
    | succ j =>
      rw [coeff_X_mul, ih, ih, Nat.stirlingFirst_succ_succ]
      push_cast
      ring

/-- The recurrence d of A373183, with signed arithmetic for the difference. -/
def d (n k i : ℕ) : ℤ :=
  if i = 0 then 0
  else if h : n = 0 then
    if i ≤ k then (Nat.stirlingFirst k (k+1-i) : ℤ) else 0
  else
    (k+1 : ℤ)^gap n * d (low n) (k+1) i -
      (k : ℤ)^(gap n+1) * d (low n) k (i-1)
termination_by n
decreasing_by all_goals exact low_smaller h

@[simp] theorem d_zero (n k : ℕ) : d n k 0 = 0 := by rw [d]; simp

theorem d_step {n : ℕ} (hn : 0 < n) (k i : ℕ) :
    d n k i = (k+1 : ℤ)^gap n * d (low n) (k+1) i -
      (k : ℤ)^(gap n+1) * d (low n) k (i-1) := by
  by_cases h : i = 0
  · simp [h]
  rw [d, ite_eq_right h, dite_eq_right hn.ne']

theorem d_start (k j : ℕ) (hj : 0 < j) :
    d 0 k (k+1-j) = Nat.stirlingFirst k j := by
  by_cases h : j ≤ k
  · rw [d, ite_eq_right (by omega : k+1-j ≠ 0), dite_eq_left rfl,
      ite_eq_left (by omega : k+1-j ≤ k), show k+1-(k+1-j) = j by omega]
  · rw [show k+1-j = 0 by omega, d_zero, Nat.stirlingFirst_eq_zero_of_lt (by omega)]
    rfl

/-- The reversed-coefficient identity, including columns above the degree.
This is the U version in A373183, Formula 6. -/
theorem U_coeff (n k j : ℕ) (hj : 0 < j) :
    (U n k).coeff j = d n k (wt n + k + 1 - j) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      rw [U_zero, rising_coeff, wt_zero, zero_add, d_start k j hj]
    have hp := Nat.pos_of_ne_zero h
    rw [U_top hp, coeff_sub, coeff_C_mul, coeff_C_mul, ih _ (low_smaller h),
      ih _ (low_smaller h), d_step hp, wt_low hp]
    rw [show wt (low n)+1+k+1-j = wt (low n)+(k+1)+1-j by omega,
        show wt (low n)+(k+1)+1-j-1 = wt (low n)+k+1-j by omega]

/-- Specialization to the ordinary row polynomials, A373183 Formula 4. -/
theorem T_reversed (n j : ℕ) (hj : 0 < j) :
    T n j = d n 1 (wt n + 2 - j) := by
  rw [T, ← U_one]
  exact U_coeff n 1 j hj

theorem U_degree (n k : ℕ) : (U n k).natDegree ≤ wt n + k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [U_coeff n k j (by omega), show wt n + k + 1 - j = 0 by omega, d_zero]

theorem rising_at_one (k : ℕ) : (rising k).eval 1 = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ, eval_mul, eval_add, eval_X, eval_C, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Evaluation of a generalized row recovers the full difference table. -/
theorem U_at_one (n k : ℕ) :
    (U n k).eval 1 = (k.factorial : ℤ) * a357990 n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases h : n = 0
    · simp [h, rising_at_one]
    rw [U_top (Nat.pos_of_ne_zero h), eval_sub, eval_mul, eval_mul, eval_C, eval_C,
        ih _ (low_smaller h), ih _ (low_smaller h), a357990_step h, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    ring

theorem R_at_one (n : ℕ) : (R n).eval 1 = a329369 n := by
  rw [← U_one, U_at_one]
  simp [a357990_first_column]

end RowPoly
end SequenceProofs
