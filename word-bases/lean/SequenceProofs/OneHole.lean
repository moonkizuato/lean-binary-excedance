module

public import SequenceProofs.WalkKernel

/-!
# A329369, Conjecture 5

The word 2^n - 2^p - 1 has one missing bit in a string of ones.
Run the Stirling update up to that zero, multiply column r by r, then
append p ones. All factorial divisions in the stated formula are in ℚ.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace RisingRows

open Polynomial RowPoly

/-- Index i-j is truncated to zero when j is larger. In this application
the first Stirling argument is positive, so this is the zero extension. -/
def singleGapCoeff (n p i : ℕ) : ℚ :=
  ((i:ℚ)-p+1) * Nat.stirlingSecond n i - Nat.stirlingSecond (n-p) (i-p) +
    ∑ j ∈ range (p-1),
      ((p:ℚ)-j-1) * Nat.stirlingSecond (n-p) (i-j) / (j.factorial : ℚ) *
      ∑ k ∈ range (j+1), ((i:ℚ)-k)^p * j.choose k * (-1)^k

theorem walk_weighted (p i : ℕ) {f : ℕ → ℚ} (hf : f 0 = 0) :
    walk p i (fun r => r * f r) =
      ((i:ℚ)-p+1) * walk p i f +
      ∑ j ∈ range (p+1), ((p:ℚ)-j-1) * f (i-j) * weight i j p := by
  rw [walk, walk, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  rw [cast_sub_mul f hf]
  ring

theorem separate_last (p i : ℕ) (f : ℕ → ℚ) (hp : 0 < p) :
    (∑ j ∈ range (p+1), ((p:ℚ)-j-1) * f (i-j) * weight i j p) =
      (∑ j ∈ range (p-1), ((p:ℚ)-j-1) * f (i-j) * weight i j p) - f (i-p) := by
  cases p with
  | zero => omega
  | succ p =>
    rw [sum_range_succ, sum_range_succ, weight_last, Nat.add_sub_cancel, Nat.cast_succ]
    ring

theorem one_hole (s p : ℕ) :
    2^(s+1+p) - 2^p - 1 = appendOnes (2*(2^s-1)) p := by
  have h := Nat.two_pow_pos s
  rw [appendOnes, show 2*(2^s-1)+1 = 2^(s+1)-1 by rw [pow_succ]; omega,
      Nat.mul_sub, mul_one, ← pow_add, add_comm p (s+1)]

theorem gap_coeff (s p i : ℕ) (hp : 0 < p) :
    (B (2^(s+1+p)-2^p-1) i : ℚ) = singleGapCoeff (s+1+p) p i := by
  let f (r : ℕ) := (Nat.stirlingSecond (s+1) r : ℚ)
  have hf : f 0 = 0 := by simp [f]
  have he : (fun r => (B (2*(2^s-1)) r : ℚ)) = (fun r => r*f r) := by
    funext r
    rw [B_even, B_ones, Nat.cast_mul]
  rw [one_hole, B_append, he, walk_weighted p i hf, separate_last p i f hp]
  have hr : walk p i f = Nat.stirlingSecond (s+1+p) i := (stirling_walk s p i).symm
  rw [hr, singleGapCoeff, Nat.add_sub_cancel, ← add_sub_assoc, add_sub_right_comm]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  unfold f
  rw [weight_sum, div_mul_eq_mul_div, mul_div_assoc]

theorem B_evaluation (x m : ℕ) :
    (a329369 (2^m*x) : ℤ) =
      ∑ i ∈ Icc 1 (wt x+1), (i.factorial : ℤ)*(i:ℤ)^m*(-1)^(wt x+1-i)*B x i := by
  rw [← R_at_one, expansion, wt_shift, eval_finsetSum]
  symm
  calc
    _ = ∑ i ∈ Icc 1 (wt x+1), (C (beta (2^m*x) i) * rising i).eval 1 := by
      refine sum_congr rfl ?_
      intro i hi
      rw [eval_mul, eval_C, rising_at_one, beta, wt_shift, sign_sub (mem_Icc.mp hi).2,
        B_shift, Nat.cast_mul, Nat.cast_pow]
      ring
    _ = _ := by
      refine sum_subset ?_ ?_
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
      · intro i hi ho
        rw [mem_range] at hi
        rw [mem_Icc] at ho
        simp [show i = 0 by omega]

/-- The printed range n > 2, 0 < p < n-1 is included. The same formula
allows the deleted bit to be the initial one, provided p < n. -/
theorem a329369_conjecture5 (n m p : ℕ) (hp : 0 < p) (hl : p < n) :
    (a329369 (2^m*(2^n-2^p-1)) : ℚ) =
      ∑ i ∈ Icc 1 n, (i.factorial : ℚ)*(i:ℚ)^m*(-1)^(n-i)*singleGapCoeff n p i := by
  obtain ⟨s, hs⟩ : ∃ s, n = s+1+p := ⟨n-p-1, by omega⟩
  subst n
  have hw : wt (2^(s+1+p)-2^p-1) + 1 = s+1+p := by
    rw [one_hole, wt_append, wt_even, wt_mersenne]
    omega
  have h := congrArg (fun a : ℤ => (a : ℚ)) (B_evaluation (2^(s+1+p)-2^p-1) m)
  rw [hw] at h
  push_cast at h
  rw [h]
  refine sum_congr rfl ?_
  intro i _
  rw [gap_coeff s p i hp]

end RisingRows
end SequenceProofs
