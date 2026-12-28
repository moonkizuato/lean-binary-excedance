module

public import SequenceProofs.Reversed

/-!
# A coefficient formula for concatenation

The source lower cutoff A001511(n+1) is 1 + v₂(n+1). It is retained
exactly, because each trailing one contributes one factor of X.
-/

@[expose] public section

open Finset

namespace SequenceProofs

namespace RowPoly

open Polynomial

/-- Number of trailing ones, defined through the 2-adic valuation of n+1. -/
def trailing (n : ℕ) : ℕ := (n+1).factorization 2

@[simp] theorem trailing_zero : trailing 0 = 0 := by simp [trailing]

theorem trailing_even (n : ℕ) : trailing (2*n) = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*n+1)

theorem trailing_odd (n : ℕ) : trailing (2*n+1) = trailing n + 1 := by
  unfold trailing
  rw [show 2*n+1+1 = 2*(n+1) by omega,
    Nat.factorization_mul (by decide : 2 ≠ 0) (Nat.succ_ne_zero _), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, add_comm]

theorem U_low_zero (n k i : ℕ) (hk : 0 < k) (hi : i ≤ trailing n) :
    (U n k).coeff i = 0 := by
  induction n using Nat.binaryRec' generalizing i with
  | zero =>
    rw [trailing_zero] at hi
    rw [U_zero, rising_coeff, Nat.eq_zero_of_le_zero hi]
    cases k with
    | zero => omega
    | succ k => simp
  | bit b n hb ih =>
    cases b with
    | false =>
      have hn : n ≠ 0 := by intro hn; cases hb hn
      rw [Nat.bit_false, trailing_even] at hi
      rw [Nat.bit_false, U_even hn, Nat.eq_zero_of_le_zero hi, delta, coeff_X_mul_zero]
    | true =>
      rw [Nat.bit_true, trailing_odd] at hi
      rw [Nat.bit_true, U_odd]
      cases i with
      | zero => rw [coeff_X_mul_zero]
      | succ i => rw [coeff_X_mul]; exact ih i (by omega)

/-- Expand U over precisely the interval of the conjectured sum. -/
theorem U_reconstruct (n k : ℕ) (hk : 0 < k) :
    (∑ i ∈ Icc (trailing n + 1) (wt n + k),
      C (d n k (wt n + k + 1 - i)) * X^i) = U n k := by
  calc
    _ = ∑ i ∈ Icc (trailing n + 1) (wt n + k), C ((U n k).coeff i) * X^i := by
      refine sum_congr rfl ?_
      intro i hi
      rw [U_coeff n k i (lt_of_lt_of_le (Nat.succ_pos _) (mem_Icc.mp hi).1)]
    _ = ∑ i ∈ range (wt n + k + 1), C ((U n k).coeff i) * X^i := by
      refine sum_subset ?_ ?_
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
      · intro i hi ho
        have := mem_range.mp hi
        rw [mem_Icc] at ho
        rw [U_low_zero n k i hk (by omega), map_zero, zero_mul]
    _ = U n k := ((U n k).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (U_degree _ _))).symm

theorem act_suffix {m q : ℕ} (hq : q < 2^m) (n : ℕ) :
    act m q (R n) = R (2^m*n + q) := by
  induction m generalizing q with
  | zero =>
    have he : q = 0 := by simpa using hq
    simp [he, act]
  | succ m ih =>
    rw [pow_succ] at hq
    rw [act, ih (q := q/2) (by omega), pow_succ', mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · rw [show 2*(2^m*n) + q = 2*(2^m*n + q/2) by omega, R_even]
      simp [h]
    · rw [show 2*(2^m*n) + q = 2*(2^m*n + q/2)+1 by omega, R_odd]
      simp [h]

theorem R_ones (i : ℕ) : R (2^i-1) = X^(i+1) := by
  induction i with
  | zero => simp
  | succ i ih => rw [mersenne_succ, R_odd, ih, pow_succ' X (i+1)]

theorem act_power {m q : ℕ} (hq : q < 2^m) {i : ℕ} (hi : 0 < i) :
    (act m q (X^i)).eval 1 = a329369 (2^m*(2^(i-1)-1)+q) := by
  have he := R_ones (i-1)
  rw [Nat.sub_add_cancel hi] at he
  rw [← he, act_suffix hq, R_at_one]

/-- The left hand side of Formula 5, with its printed range. -/
def lhs5 (n k m q : ℕ) : ℤ :=
  ∑ i ∈ Icc (trailing n + 1) (wt n + k),
    d n k (wt n + k + 1 - i) * a329369 (2^m*(2^(i-1)-1)+q)

theorem lhs5_eval (n : ℕ) {k m q : ℕ} (hk : 0 < k) (hq : q < 2^m) :
    lhs5 n k m q = (act m q (U n k)).eval 1 := by
  rw [← U_reconstruct n k hk, act_sum, eval_finsetSum]
  refine sum_congr rfl ?_
  intro i hi
  have hp := lt_of_lt_of_le (Nat.succ_pos _) (mem_Icc.mp hi).1
  rw [act_mul, eval_mul, eval_C, act_power hq hp]

theorem concat_lt (n : ℕ) {m q : ℕ} (h : q < 2^m) : 2^m*n + q < 2^(n.size + m) := by
  have hh := Nat.mul_le_mul_left (2^m) (Nat.lt_size_self n)
  rw [add_comm n.size, pow_add]
  rw [Nat.mul_succ] at hh
  omega

theorem concat_size {n m q : ℕ} (hn : 0 < n) (h : q < 2^m) :
    (2^m*n + q).size = n.size + m := by
  refine le_antisymm (Nat.size_le.mpr (concat_lt n h)) ?_
  rw [size_of_pos hn, show Nat.log 2 n + 1 + m = m + Nat.log 2 n + 1 by omega]
  apply Nat.lt_size.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')).trans (Nat.le_add_right _ _)

end RowPoly
end SequenceProofs
