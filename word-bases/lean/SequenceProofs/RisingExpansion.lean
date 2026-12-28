module

public import SequenceProofs.ExtendedStirling

/-!
# Diagonalizing the zero-bit operator

The signs of the coefficients in the rising factorial basis alternate.
Chaining any number of trailing zeros now contributes just a power of
the column index. At x = 1 this proves A329369 (4).
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace RisingRows

open Polynomial RowPoly

/-- We use a sum in the exponent to avoid truncated subtraction. -/
def beta (n i : ℕ) : ℤ := (-1 : ℤ)^(wt n + 1 + i) * B n i

@[simp] theorem beta_empty (n : ℕ) : beta n 0 = 0 := by simp [beta]

theorem beta_above {n i : ℕ} (h : wt n+1 < i) : beta n i = 0 := by
  simp [beta, B_above h]

theorem beta_even (n i : ℕ) : beta (2*n) i = beta n i * i := by
  simp only [beta, B_even, wt_even, Nat.cast_mul]
  ring

theorem beta_odd (n i : ℕ) :
    beta (2*n+1) (i+1) = beta n i - beta n (i+1) * (i+1 : ℤ) := by
  simp only [beta, wt_odd, B_odd, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [show wt n+1+1+(i+1) = (wt n+1+i)+2 by omega, pow_add,
      show wt n+1+(i+1) = (wt n+1+i)+1 by omega, pow_succ]
  ring

theorem X_sum (n : ℕ) :
    X * (∑ i ∈ range (wt n+2), C (beta n i) * rising i) =
      ∑ i ∈ range (wt n+2+1), C (beta (2*n+1) i) * rising i := by
  rw [sum_range_succ' (fun i => C (beta (2*n+1) i) * rising i), beta_empty, map_zero,
    zero_mul, add_zero, mul_sum]
  simp only [beta_odd, map_sub, map_mul, sub_mul, sum_sub_distrib]
  have hs : (∑ i ∈ range (wt n+2), C (beta n (i+1)) * C ((i:ℤ)+1) * rising (i+1)) =
      ∑ i ∈ range (wt n+2), C (beta n i) * C (i:ℤ) * rising i := by
    let f (i : ℕ) := C (beta n i) * C (i:ℤ) * rising i
    have h : (∑ i ∈ range (wt n+2), f (i+1)) = ∑ i ∈ range (wt n+2), f i := by
      have hh := sum_range_succ' f (wt n+2)
      rw [sum_range_succ f (wt n+2)] at hh
      simpa [f, beta_above (by omega : wt n+1 < wt n+2)] using hh.symm
    simpa only [f, Nat.cast_succ] using h
  rw [hs, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_left_comm, X_rising]
  ring

theorem delta_sum_B (n : ℕ) :
    delta (∑ i ∈ range (wt n+2), C (beta n i) * rising i) =
      ∑ i ∈ range (wt n+2), C (beta (2*n) i) * rising i := by
  have h (p : ℤ[X]) : delta p = act 1 0 p := by simp [act]
  rw [h, act_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [act_mul, ← h, delta_rising, beta_even, map_mul, mul_assoc]

theorem expansion (n : ℕ) :
    R n = ∑ i ∈ range (wt n+2), C (beta n i) * rising i := by
  induction n using Nat.binaryRec with
  | zero =>
    simp [beta]
  | bit b n ih =>
    cases b with
    | false => rw [Nat.bit_false, R_even, wt_even, ih, delta_sum_B]
    | true => rw [Nat.bit_true, R_odd, wt_odd, ih, X_sum]

theorem wt_shift (n m : ℕ) : wt (2^m*n) = wt n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, wt_even, ih]

theorem sign_sub {a b : ℕ} (h : b ≤ a) : (-1:ℤ)^(a+b) = (-1:ℤ)^(a-b) := by
  rw [show a+b = a-b+2*b by omega, pow_add, pow_mul, show (-1:ℤ)^2 = 1 by decide,
    one_pow, mul_one]

theorem shifted_row (k m : ℕ) :
    R (2^m*(2*k+1)) =
      ∑ i ∈ Icc 1 (wt k+2), C ((-1:ℤ)^(wt k+2-i)*a358612 k i*(i:ℤ)^m) * rising i := by
  rw [expansion, wt_shift, wt_odd]
  have hs : (∑ i ∈ Icc 1 (wt k+2), C (beta (2^m*(2*k+1)) i) * rising i) =
      ∑ i ∈ range (wt k+1+2), C (beta (2^m*(2*k+1)) i) * rising i := by
    refine sum_subset ?_ ?_
    · intro i hi
      exact mem_range.mpr (by have := mem_Icc.mp hi; omega)
    · intro i hi ho
      rw [mem_range] at hi
      rw [mem_Icc] at ho
      have hz : i = 0 := by omega
      simp [hz]
  rw [← hs]
  refine sum_congr rfl ?_
  intro i hi
  rw [beta, wt_shift, wt_odd, B_shift, Nat.cast_mul, Nat.cast_pow,
    sign_sub (mem_Icc.mp hi).2, a358612, mul_comm ((i:ℤ)^m), ← mul_assoc]

/-- Conjecture 4 of A329369 and the equivalent sum in A358612.
Adding two to the exponent preserves parity and makes it nonnegative. -/
theorem a329369_conjecture4 (m k : ℕ) :
    (a329369 (2^m*(2*k+1)) : ℤ) =
      ∑ i ∈ Icc 1 (wt k+2), (i.factorial : ℤ)*i^m*a358612 k i*(-1)^(wt k+2-i) := by
  rw [← R_at_one, shifted_row, eval_finsetSum]
  refine sum_congr rfl ?_
  intro i _
  rw [eval_mul, eval_C, rising_at_one]
  ring

end RisingRows
end SequenceProofs
