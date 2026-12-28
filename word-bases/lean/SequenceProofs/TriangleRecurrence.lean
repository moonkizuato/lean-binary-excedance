module

public import SequenceProofs.A380179

/-!
# The interior recurrence of A380179

In each nonfinal outer term, lowering k cancels one factor in (k-i)!.
After adding the two columns this leaves precisely the factor i+1
which shifts n to n+1.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Kurkov

private theorem summand_next_n {n i : ℕ} (hi : i ≤ n) (k j : ℕ) :
    summand (n+1) k i j = ((i:ℚ)+1) * summand n k i j := by
  rw [summand, summand, Nat.sub_add_comm hi, show n-i+1+j = n-i+j+1 by omega, pow_succ]
  ring

private theorem summand_next_k {k i : ℕ} (hi : i ≤ k) (n j : ℕ) :
    ((k:ℚ)+1-i) * summand n (k+1) i j = - summand n k i j := by
  have hp : ((k-i+1 : ℕ):ℚ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
  have hx : (k:ℚ)+1-i = ↑(k-i+1 : ℕ) := by
    rw [Nat.cast_succ, Nat.cast_sub hi]
    ring
  rw [summand, summand, hx, Nat.sub_add_comm hi, pow_succ, Nat.factorial_succ,
    Nat.cast_mul, ← mul_div_assoc, mul_left_comm (j.factorial:ℚ) (↑(k-i+1 : ℕ) : ℚ),
    mul_div_mul_left _ _ hp]
  ring

private theorem doubleSum_next {n k : ℕ} (hk : k+1 ≤ n) :
    doubleSum (n+1) (k+1) = ((k:ℚ)+2) * doubleSum n (k+1) + doubleSum n k := by
  unfold doubleSum
  rw [sum_range_succ, sum_range_succ (fun i => ∑ j ∈ range (i+2), summand n (k+1) i j),
    mul_add]
  conv_rhs => rw [add_right_comm, mul_sum, ← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) ?_
  · intro i hi
    have hik := mem_range_succ_iff.mp hi
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    have h := summand_next_k hik n j
    rw [summand_next_n (by omega : i ≤ n)]
    calc
      _ = ((k:ℚ)+2)*summand n (k+1) i j - ((k:ℚ)+1-i)*summand n (k+1) i j := by ring
      _ = _ := by rw [h, sub_neg_eq_add]
  · rw [mul_sum]
    refine sum_congr rfl ?_
    intro j _
    rw [summand_next_n hk, Nat.cast_succ]
    ring

theorem a380179_next {n k : ℕ} (hk : k+1 ≤ n) :
    a380179 (n+1) (k+1) = ((k:ℚ)+2) * a380179 n (k+1) + a380179 n k +
      ((k:ℚ)+1)*(n+1).choose (k+1) := by
  unfold a380179
  rw [doubleSum_next hk, Nat.choose_succ_succ (n+1) k, Nat.cast_add]
  ring

@[simp] theorem a380179_first (n : ℕ) : a380179 n 0 = 1 := by
  rw [a380179, doubleSum, sum_range_one, sum_range_succ, sum_range_one]
  simp [summand]

end Kurkov
end SequenceProofs
