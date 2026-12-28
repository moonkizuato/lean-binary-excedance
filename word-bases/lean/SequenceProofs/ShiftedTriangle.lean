module

public import SequenceProofs.SignedCoordinates

/-!
# The correction term as a binomial transform

The reversed row V is the sum of a Pascal row and the binomial
transform of the signed coefficients D. After m further zeros every
coordinate i of D has simply been multiplied by (i+1)^m.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Kurkov

def correction (n m j : ℕ) : ℤ :=
  ∑ i ∈ range (wt n), D n i * ((i:ℤ)+1)^m * i.choose j

theorem correction_zero (n j : ℕ) :
    correction n 0 j = ∑ i ∈ range (wt n), D n i * (i.choose j : ℤ) := by
  simp [correction]

theorem correction_odd_zero (n : ℕ) : correction (2*n+1) 0 0 = correction n 0 0 := by
  rw [correction_zero, correction_zero, wt_odd, sum_range_succ']
  simp [D_odd]

theorem correction_odd (n j : ℕ) :
    correction (2*n+1) 0 (j+1) = correction n 0 j + correction n 0 (j+1) := by
  simp only [correction_zero, wt_odd]
  rw [sum_range_succ', D_odd_zero, zero_mul, add_zero, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [D_odd, Nat.choose_succ_succ, Nat.cast_add, mul_add]

theorem correction_step (n m j : ℕ) :
    correction n (m+1) j = ((j:ℤ)+1)*(correction n m j + correction n m (j+1)) := by
  unfold correction
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [pow_succ, mul_assoc _ _ (i.choose j : ℤ),
    mul_assoc _ ((i:ℤ)+1) (i.choose j : ℤ), choose_spectral]
  ring

theorem correction_even (n j : ℕ) :
    correction (2*n) 0 j =
      ((j:ℤ)+1)*(correction n 0 j + correction n 0 (j+1)) +
      ((wt n:ℤ)*(wt n).choose j - if j = wt n then (wt n:ℤ) else 0) := by
  rw [← extra_eval, ← correction_step n 0, correction_zero, wt_even, correction,
    ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [D_even, pow_one]
  ring

theorem V_transform (n j : ℕ) :
    V n j = ((wt n).choose j : ℤ) + correction n 0 j := by
  induction n using Nat.binaryRec generalizing j with
  | zero => simpa only [pow_zero, Nat.sub_self, wt_zero, correction, range_zero, sum_empty,
        add_zero] using V_ones 0 j
  | bit bit n ih =>
    cases bit with
    | false =>
      rw [Nat.bit_false, V_even, ih, ih, wt_even, correction_even]
      have h := choose_spectral (wt n) j
      calc
        _ = ((j:ℤ)+1)*(((wt n).choose j : ℤ) + (wt n).choose (j+1)) +
            ((j:ℤ)+1)*(correction n 0 j + correction n 0 (j+1)) -
            (if j = wt n then (wt n:ℤ) else 0) := by ring
        _ = _ := by rw [← h]; ring
    | true =>
      rw [Nat.bit_true, wt_odd]
      cases j with
      | zero =>
        rw [V_odd_zero, ih, correction_odd_zero, Nat.choose_zero_right, Nat.choose_zero_right]
      | succ j =>
        rw [V_odd, ih, ih, correction_odd, Nat.choose_succ_succ, Nat.cast_add]
        ring

theorem wt_zeros (m n : ℕ) : wt (2^m*n) = wt n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, wt_even, ih]

/-- A row-level identity valid for every n, shift m and column j. -/
theorem shifted_V (n m j : ℕ) :
    V (2^m*n) j = V (2^m*(2^wt n-1)) j + correction n m j := by
  induction m generalizing j with
  | zero => rw [pow_zero, one_mul, one_mul, V_ones, V_transform]
  | succ m ih =>
    rw [pow_succ', mul_assoc 2, mul_assoc 2 (2^m), V_even, V_even, ih, ih,
      wt_zeros, wt_zeros, wt_mersenne, correction_step]
    ring

theorem shifted_count (n m : ℕ) :
    a380944 (2^m*n) = a380944 (2^m*(2^wt n-1)) +
      ∑ i ∈ range (wt n), ((i:ℤ)+1)^m * D n i := by
  rw [← V_first, shifted_V, V_first, correction]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro i _
  rw [Nat.choose_zero_right, Nat.cast_one, mul_one, mul_comm]

def signedSum (m k : ℕ) : ℤ :=
  ∑ i ∈ Icc 1 (wt k), ((i:ℤ)+1)^m * T k i * (-1:ℤ)^(wt k-i)

theorem signedSum_eq (m k : ℕ) :
    signedSum m k = ∑ i ∈ range (wt (2*k+1)), ((i:ℤ)+1)^m * D (2*k+1) i := by
  rw [signedSum, wt_odd, sum_range_succ', D_odd_zero, mul_zero, add_zero]
  symm
  refine sum_nbij' (fun i => i+1) (fun i => i-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
  · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
  · intro i _; omega
  · intro i hi; rw [mem_Icc] at hi; omega
  · intro i hi
    rw [D_odd, D_printed (mem_range.mp hi), mul_assoc]

/-- First repair. The all-ones term must have weight wt(k)+1. -/
theorem a380971_first_corrected (m k : ℕ) :
    a380944 (2^m*(2*k+1)) =
      a380944 (2^m*(2^(wt k+1)-1)) + signedSum m k := by
  rw [shifted_count (2*k+1) m, signedSum_eq, wt_odd]

end Kurkov
end SequenceProofs
