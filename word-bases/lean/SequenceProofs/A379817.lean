module

public import SequenceProofs.Interpolation

/-!
# The four A379817 conjectures

The sequence defined here starts with the unique solution of the original
system, not with an assumed coefficient formula. Both the residual and its
normalization live in ℚ. The proofs give the exact nonzero denominator.
-/

@[expose] public section

open Finset

namespace SequenceProofs

/-- Choose the unique solution from the original equations. -/
noncomputable def weights (k : ℕ) : Fin k → ℚ :=
  Classical.choose (a379817_unique_coefficients k).1.exists

theorem weights_solve (k : ℕ) : Solves k (weights k) :=
  Classical.choose_spec (a379817_unique_coefficients k).1.exists

theorem weights_eq (k : ℕ) (j : Fin k) :
    weights k j = -(signedFirst (k+2) (j.val+2) : ℚ) :=
  (a379817_unique_coefficients k).2 _ (weights_solve k) j

/-- The f(n,k) from the entry. The sum is empty when k = 0. -/
noncomputable def residual (n k : ℕ) : ℚ :=
  moment n k - ∑ j : Fin k, weights k j * (moment n j : ℚ)

/-- The normalized triangle. Only 0 ≤ k ≤ wt n is printed in each row. -/
noncomputable def a379817 (n k : ℕ) : ℚ :=
  residual n k / residual (2^k-1) k

theorem residual_eval (n k : ℕ) :
    residual n k = ((k+1).factorial : ℚ)^2 * row n k := by
  have h := congrArg (fun a : ℤ => (a : ℚ)) (moment_reduced n k)
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h
  rw [residual, solution_unique (weights_solve k)]
  simp only [solution, neg_mul, sum_neg_distrib, sub_neg_eq_add]
  rw [Fin.sum_univ_eq_sum_range (fun j => (coeff k j : ℚ) * (moment n j : ℚ)) k]
  exact h

/-- First conjecture. -/
theorem a379817_denominator (k : ℕ) :
    residual (2^k-1) k = ((k+1).factorial : ℚ)^2 := by
  rw [residual_eval, row_mersenne, Nat.stirlingSecond_self]
  simp

theorem denominator_ne_zero (k : ℕ) : residual (2^k-1) k ≠ 0 := by
  rw [a379817_denominator]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')

/-- In particular all entries are nonnegative integers, and the extension
past column wt n is zero. -/
theorem a379817_eq_row (n k : ℕ) : a379817 n k = row n k := by
  unfold a379817
  rw [residual_eval n k, ← a379817_denominator, mul_div_cancel_left₀ _ (denominator_ne_zero k)]

/-- Third conjecture. The equality includes the zero extension for k > r. -/
theorem a379817_stirling_rows (r k : ℕ) :
    a379817 (2^r-1) k = Nat.stirlingSecond (r+1) (k+1) := by
  rw [a379817_eq_row, row_mersenne]

/-- Fourth conjecture. See aux_base, aux_zero_succ, aux_odd and aux_even
for the defining equations of the reversed array. -/
theorem a379817_reversed {n k : ℕ} (h : k ≤ wt n) :
    a379817 n k = aux n (wt n-k) := by
  rw [a379817_eq_row, aux_rev h]

/-- The left edge and the right edge, directly from their OEIS definitions. -/
theorem a379817_edges (n : ℕ) :
    a379817 n 0 = a329369 n ∧ a379817 n (wt n) = a341392 n := by
  simp only [a379817_eq_row, row_first, row_last_eq, and_self]

end SequenceProofs
