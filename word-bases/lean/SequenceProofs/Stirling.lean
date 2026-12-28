module

public import SequenceProofs.FactorialBasis

/-!
# The signed Stirling identity

A first difference deletes the constant term in a falling factorial.
This makes the column transform triangular, with leading coefficient one.
The entire argument takes place in the integers.
-/

@[expose] public section

open Finset

namespace SequenceProofs

/-- Signed Stirling number of the first kind. Mathlib's stirlingFirst is unsigned. -/
def signedFirst (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n-k) * Nat.stirlingFirst n k

theorem signedFirst_self (n : ℕ) : signedFirst n n = 1 := by
  simp [signedFirst, Nat.stirlingFirst_self]

theorem signedFirst_above {n k : ℕ} (h : n < k) : signedFirst n k = 0 := by
  simp [signedFirst, Nat.stirlingFirst_eq_zero_of_lt h]

@[simp] theorem signedFirst_zero (n : ℕ) : signedFirst (n+1) 0 = 0 := by
  simp [signedFirst]

theorem signedFirst_step (n k : ℕ) :
    signedFirst (n+1) (k+1) = signedFirst n k - (n:ℤ) * signedFirst n (k+1) := by
  by_cases h : k < n
  · unfold signedFirst
    rw [Nat.stirlingFirst_succ_succ, show n+1-(k+1) = n-k by omega,
        show n-k = n-(k+1)+1 by omega, pow_succ]
    push_cast
    ring
  · rw [signedFirst_above (show n < k+1 by omega), mul_zero, sub_zero]
    simp [signedFirst, Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_eq_zero_of_lt
      (show n < k+1 by omega)]

theorem basis_expansion (k : ℕ) (z : ℤ) :
    basis k z = ∑ j ∈ range (k+1), signedFirst (k+1) (j+1) * z^j := by
  induction k with
  | zero => simp [basis, signedFirst_self]
  | succ k ih =>
    have shift : (∑ j ∈ range (k+1+1), signedFirst (k+1) j * z^j) =
        z * ∑ j ∈ range (k+1), signedFirst (k+1) (j+1) * z^j := by
      rw [sum_range_succ', signedFirst_zero, zero_mul, add_zero, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [pow_succ]
      ring
    have trunc : (∑ j ∈ range (k+1+1), (↑(k+1 : ℕ) : ℤ) *
        signedFirst (k+1) (j+1) * z^j) =
        (↑(k+1 : ℕ) : ℤ) * ∑ j ∈ range (k+1), signedFirst (k+1) (j+1) * z^j := by
      rw [sum_range_succ, signedFirst_above (Nat.lt_succ_self (k+1))]
      simp only [mul_zero, zero_mul, add_zero, mul_assoc, mul_sum]
    rw [basis, ih]
    simp only [signedFirst_step (k+1), sub_mul, sum_sub_distrib]
    rw [shift, trunc]
    simp only [Nat.cast_add, Nat.cast_one]

/-- Signed coefficient with column j corresponding to the j trailing zeros. -/
def coeff (k j : ℕ) : ℤ := signedFirst (k+2) (j+2)

@[simp] theorem coeff_self (k : ℕ) : coeff k k = 1 := signedFirst_self _

theorem basis_difference (k : ℕ) (z : ℤ) :
    (∑ j ∈ range (k+1), coeff k j * ((z+1)^(j+1) - z^(j+1))) =
      (k+1 : ℤ) * basis k z := by
  have h1 := basis_expansion (k+1) (z+1)
  have h2 := basis_expansion (k+1) z
  rw [sum_range_succ', pow_zero, mul_one] at h1 h2
  have h := congrArg₂ (fun a b : ℤ => a-b) h1 h2
  rw [add_sub_add_right_eq_sub, ← sum_sub_distrib] at h
  simp only [← mul_sub] at h
  unfold coeff
  rw [← h, basis_shift, basis]
  ring

/-- The central identity holds for every index n and every column k, even
beyond the end of a row. Those extra zeros give the interpolation equations. -/
theorem stirling_moment (n k : ℕ) :
    (∑ j ∈ range (k+1), coeff k j * moment n j) =
      ((k+1).factorial : ℤ)^2 * row n k := by
  calc
    _ = evalWord n (fun z => ∑ j ∈ range (k+1),
          coeff k j * ((z+1)^(j+1) - z^(j+1))) := by
      rw [evalWord_sum]
      refine sum_congr rfl ?_
      intro j _
      rw [moment_eval, evalWord_mul]
    _ = evalWord n (fun z => (k+1 : ℤ) * basis k z) := by simp only [basis_difference]
    _ = _ := by
      rw [evalWord_mul, evalWord_basis, Nat.factorial_succ]
      push_cast
      ring

theorem moment_reduced (n k : ℕ) :
    moment n k + (∑ j ∈ range k, coeff k j * moment n j) =
      ((k+1).factorial : ℤ)^2 * row n k := by
  have h := stirling_moment n k
  rw [sum_range_succ, coeff_self, one_mul, add_comm] at h
  exact h

/-- The general form of A329369 Conjecture 9. The sum is zero-based,
so j here corresponds to the source's index j+1. Explicitly set the
out-of-row entry to zero instead of truncating a negative index to zero. -/
theorem a329369_stirling (n m : ℕ) :
    (a329369 (2^m * (2*n+1)) : ℤ) =
      ((m+1).factorial : ℤ)^2 * (if m ≤ wt n then (aux n (wt n-m) : ℤ) else 0) -
        ∑ j ∈ range m, signedFirst (m+2) (j+2) * a329369 (2^j * (2*n+1)) := by
  have he : (if m ≤ wt n then (aux n (wt n-m) : ℤ) else 0) = row n m := by
    split
    · rename_i h
      rw [aux_rev h]
    · rename_i h
      rw [row_vanish (lt_of_not_ge h)]
      rfl
  rw [he]
  exact eq_sub_of_add_eq (moment_reduced n m)

end SequenceProofs
