module

public import SequenceProofs.Reversed

/-!
# The common edge of the two triangular arrays

The top coefficient of a polynomial does not change on multiplication
by X. For a degree-r polynomial with r positive, delta multiplies the
top coefficient by r. These are also the updates for the last entry
of the division-free triangle.
-/

@[expose] public section

open Finset

namespace SequenceProofs

namespace RowPoly

open Polynomial

theorem delta_edge (p : ℤ[X]) {w : ℕ} (h : p.natDegree ≤ w+1) :
    (delta p).coeff (w+1) = p.coeff (w+1) * (w+1 : ℤ) := by
  have he := delta_sum p h 0 (w+1)
  simp only [pow_zero, one_mul, zero_add] at he
  rw [he, sum_eq_single_of_mem (w+1) (self_mem_range_succ _)]
  · simp [kernel, Nat.choose_succ_self_right]
  · intro j hj hj'
    rw [kernel_above (lt_of_le_of_ne (mem_range_succ_iff.mp hj) hj'), mul_zero]

theorem T_edge (n : ℕ) : T n (wt n + 1) = (row n (wt n) : ℤ) := by
  unfold T
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false, R_even, wt_even, delta_edge _ (R_degree n), ih,
        row_even, row_vanish (Nat.lt_succ_self _)]
      simp [mul_comm]
    | true =>
      rw [Nat.bit_true, R_odd, wt_odd, coeff_X_mul, ih, row_odd_succ,
        row_vanish (Nat.lt_succ_self _)]
      simp

/-- The special value noted after A373183 Formula 4. -/
theorem d_first (n : ℕ) : d n 1 1 = a341392 n := by
  have h := T_reversed n (wt n+1) (Nat.succ_pos _)
  rw [T_edge, row_last_eq, show wt n + 2 - (wt n + 1) = 1 by omega] at h
  exact h.symm

end RowPoly
end SequenceProofs
