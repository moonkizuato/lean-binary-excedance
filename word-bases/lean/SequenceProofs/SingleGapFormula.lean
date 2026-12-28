module

public import SequenceProofs.OneHole

/-!
# A shorter coefficient for MathOverflow 434911

One omitted one-bit changes an ordinary Stirling update into a diagonal
update. The missing off-diagonal contribution propagates as a binomial
sum. This removes the inner alternating sum and every factorial division.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace RisingRows

/-- A non-alternating binomial sum, depending on the number of ones
before the omitted bit, the number after it, and the column. -/
def loss (s p i : ℕ) : ℕ :=
  ∑ j ∈ range (p+1), p.choose j * Nat.stirlingSecond (s+1+j) i

theorem second_update (s i : ℕ) (hs : 0 < s) :
    Nat.stirlingSecond (s+1) i =
      i * Nat.stirlingSecond s i + Nat.stirlingSecond s (i-1) := by
  cases i with
  | zero => cases s with
    | zero => omega
    | succ s => simp
  | succ i => rw [Nat.add_sub_cancel, Nat.stirlingSecond_succ_succ]

@[simp] theorem loss_zero (s p : ℕ) : loss s p 0 = 0 := by
  refine sum_eq_zero ?_
  intro j _
  rw [show s+1+j = s+j+1 by omega]
  simp

theorem pascal_sum (p : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range (p+1+1), (p+1).choose j * f j) =
      ∑ j ∈ range (p+1), p.choose j * (f j + f (j+1)) := by
  rw [sum_range_succ', Nat.choose_zero_right, one_mul]
  simp only [Nat.choose_succ_succ, add_mul, mul_add, sum_add_distrib]
  have he : (∑ j ∈ range (p+1), p.choose (j+1) * f (j+1)) + f 0 =
      ∑ j ∈ range (p+1), p.choose j * f j := by
    have h := sum_range_succ' (fun j => p.choose j * f j) (p+1)
    rw [sum_range_succ _ (p+1)] at h
    simpa using h.symm
  rw [← he]
  ac_rfl

theorem loss_step (s p i : ℕ) :
    loss s (p+1) i = (i+1) * loss s p i + loss s p (i-1) := by
  unfold loss
  rw [pascal_sum p (fun j => Nat.stirlingSecond (s+1+j) i), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  rw [← Nat.add_assoc, second_update (s+1+j) i (by omega)]
  ring

theorem append_last_one (n p : ℕ) :
    appendOnes n (p+1) = 2 * appendOnes n p + 1 := by
  have hp : 0 < 2^p*(n+1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
  rw [appendOnes, appendOnes, pow_succ', mul_assoc]
  omega

/-- An equality in natural numbers. In particular the short formula
never subtracts a larger number from a smaller one. -/
theorem missing_transition (s p i : ℕ) :
    B (appendOnes (2*(2^s-1)) p) i + loss s p (i-1) =
      Nat.stirlingSecond (s+1+p+1) i := by
  induction p generalizing i with
  | zero =>
    simp only [appendOnes, pow_zero, one_mul, Nat.add_sub_cancel, B_even, B_ones,
      loss, zero_add, sum_range_one, Nat.choose_zero_right, Nat.add_zero]
    rw [second_update (s+1) i (Nat.succ_pos _)]
  | succ p ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [append_last_one, B_odd, Nat.add_sub_cancel, loss_step, ← Nat.add_assoc (s+1) p 1,
        Nat.stirlingSecond_succ_succ (s+1+p+1) i, ← ih i, ← ih (i+1), Nat.add_sub_cancel]
      ring

/-- Short coefficient in the question's indexing. -/
def shortCoeff (n p i : ℕ) : ℕ :=
  Nat.stirlingSecond (n+1) i -
    ∑ j ∈ range (p+1), p.choose j * Nat.stirlingSecond (n-p+j) (i-1)

theorem short_identity (n p i : ℕ) (hl : p < n) :
    shortCoeff n p i = B (2^n-2^p-1) i := by
  obtain ⟨s, hs⟩ : ∃ s, n = s+1+p := ⟨n-p-1, by omega⟩
  subst n
  rw [shortCoeff, one_hole, Nat.add_sub_cancel, ← missing_transition]
  exact Nat.add_sub_cancel _ _

/-- The original and the shorter coefficients agree separately,
prior to any cancellation in the outer sum over i. -/
theorem simplify_singleGapCoeff (n p i : ℕ) (hp : 0 < p) (hl : p < n) :
    singleGapCoeff n p i = (shortCoeff n p i : ℚ) := by
  rw [short_identity n p i hl]
  obtain ⟨s, hs⟩ : ∃ s, n = s+1+p := ⟨n-p-1, by omega⟩
  subst n
  exact (gap_coeff s p i hp).symm

/-- A version over the integers only. Unlike the formula with a
denominator, this includes p = 0, the omission of the final bit. -/
theorem shorter_evaluation (n m p : ℕ) (hl : p < n) :
    (a329369 (2^m*(2^n-2^p-1)) : ℤ) =
      ∑ i ∈ Icc 1 n, (i.factorial:ℤ)*(i:ℤ)^m*(-1)^(n-i)*shortCoeff n p i := by
  have hw : wt (2^n-2^p-1) + 1 = n := by
    obtain ⟨s, hs⟩ : ∃ s, n = s+1+p := ⟨n-p-1, by omega⟩
    subst n
    rw [one_hole, wt_append, wt_even, wt_mersenne]
    omega
  rw [B_evaluation, hw]
  refine sum_congr rfl ?_
  intro i _
  rw [short_identity n p i hl]

end RisingRows
end SequenceProofs
