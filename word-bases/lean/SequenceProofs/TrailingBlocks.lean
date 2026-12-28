module

public import SequenceProofs.BlockExpansion

/-!
# A329369, Conjecture 8

Move trailing ones across the signed mask functional, then use the
same polynomial expansion as for the leading runs in A373183.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Blocks

open RowPoly Polynomial

theorem act_delta (n : ℕ) (p : ℤ[X]) :
    act n 0 (delta p) = act (n+1) 0 p := by
  induction n with
  | zero => simp [act]
  | succ n ih =>
    have h (w : ℕ) (r : ℤ[X]) : act (w+1) 0 r = delta (act w 0 r) := by
      simpa only [mul_zero] using act_even w 0 r
    rw [h n (delta p), ih, h (n+1) p]

theorem word_shift (n k : ℕ) (p : ℤ[X]) :
    evalWord (2^n*(2*k+1)-1) (fun z => p.eval z) =
      evalWord k (fun z => (act n 0 (X*p)).eval z) := by
  induction n generalizing p with
  | zero =>
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, evalWord_even, act, eval_mul, eval_X]
  | succ n ih =>
    have hp : 0 < 2^n*(2*k+1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    have he : 2^(n+1)*(2*k+1)-1 = 2*(2^n*(2*k+1)-1)+1 := by
      rw [pow_succ', mul_assoc]
      omega
    rw [he, evalWord_odd]
    have ht := ih ((X*p).comp (X+1)-X*p)
    rw [← delta, act_delta] at ht
    simpa only [eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_mul] using ht

theorem word_power (k q : ℕ) :
    evalWord k (fun z => z^q) = a329369 (2^q*k) := by
  rw [← evalWord_one, evalWord_shift]
  simp

theorem word_P (k : ℕ) {s i : ℕ} (hi : i ≤ s) :
    evalWord k (fun z => (P s i).eval z) =
      ∑ q ∈ range (i+1), L s i q * a329369 (2^(q+1)*k) := by
  rw [P_sum hi]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, evalWord_sum]
  refine sum_congr rfl ?_
  intro q _
  rw [evalWord_mul, word_power]

theorem word_block (m n k : ℕ) :
    (a329369 (2^m*(2^n*(2*k+1)-1)) : ℤ) =
      ∑ i ∈ range (m+1), diff (m+1) (m-i) n * evalWord k (fun z => (P m i).eval z) := by
  have he : (fun z : ℤ => z^m) = fun z => (X^m : ℤ[X]).eval z := by simp
  rw [← word_power, he, word_shift n k (X^m), ← pow_succ', block_expansion]
  simp only [eval_finsetSum, eval_mul, eval_C, evalWord_sum]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl ?_
  intro i hi
  rw [evalWord_mul, Nat.add_sub_cancel, Nat.sub_sub_self (mem_range_succ_iff.mp hi)]

/-- Formula 8, with L(m,m,q) defined by the same W expression as the
other columns. The last row of L is the Kronecker delta. The identity
also holds at n = 0. -/
theorem a329369_conjecture8 (m n k : ℕ) :
    (a329369 (2^m*(2^n*(2*k+1)-1)) : ℤ) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (m-i+1), ∑ q ∈ range (i+1),
        ((m-i).choose j : ℤ) * ((m-j+1 : ℕ) : ℤ)^n *
          a329369 (2^(q+1)*k) * L m i q * (-1)^j := by
  rw [word_block]
  refine sum_congr rfl ?_
  intro i hi
  rw [diff_sum, word_P k (mem_range_succ_iff.mp hi), sum_mul]
  refine sum_congr rfl ?_
  intro j hj
  rw [mul_sum, Nat.cast_succ, Nat.cast_sub (by have := mem_range.mp hj; omega : j ≤ m)]
  refine sum_congr rfl ?_
  intro q _
  rw [show (m : ℤ)+1-j = m-j+1 by ring]
  ring

end Blocks
end SequenceProofs
