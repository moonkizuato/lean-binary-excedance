module

public import SequenceProofs.WalkKernel

/-!
# Normalizing the double sum of A380179

Retain the original rational divisions. On the diagonal we reflect the
outer sum, then group by total index. Each group is an order-s finite
difference of a monic degree-s polynomial divided by s!, hence one.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Kurkov

open RisingRows

def summand (n k i j : ℕ) : ℚ :=
  ((i:ℚ)+1)^(n-i+j) * (-1)^(k-i) / ((j.factorial:ℚ)*(k-i).factorial)

def doubleSum (n k : ℕ) : ℚ :=
  ∑ i ∈ range (k+1), ∑ j ∈ range (i+2), summand n k i j

def a380179 (n k : ℕ) : ℚ := -((n+1).choose k : ℚ) + doubleSum n k

private theorem regroup (N : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ i ∈ range (N+1), ∑ j ∈ range (N-i+1), f i j) =
      ∑ s ∈ range (N+1), ∑ i ∈ range (s+1), f i (s-i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ (fun s => ∑ i ∈ range (s+1), f i (s-i)),
      ← ih, sum_range_succ (fun i => f i (N+1-i)), Nat.sub_self, sum_range_one,
      ← add_assoc]
    refine congrArg (· + f (N+1) 0) ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    have h := mem_range_succ_iff.mp hi
    rw [Nat.sub_add_comm h, sum_range_succ]

def reflected (k r j : ℕ) : ℚ :=
  ((k:ℚ)+1-r)^(r+j) * (-1)^r / ((j.factorial:ℚ)*r.factorial)

private theorem reflected_group (k s : ℕ) :
    (∑ r ∈ range (s+1), reflected k r (s-r)) = 1 := by
  calc
    _ = weight (k+1) s s := by
      rw [weight_sum, div_eq_mul_inv, sum_mul]
      refine sum_congr rfl ?_
      intro r hr
      have h := mem_range_succ_iff.mp hr
      have hp : (s.choose r : ℚ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos h)).ne'
      rw [← div_eq_mul_inv, reflected, Nat.add_sub_of_le h, Nat.cast_succ,
        ← Nat.choose_mul_factorial_mul_factorial h, Nat.cast_mul, Nat.cast_mul]
      rw [show (s.choose r:ℚ)*r.factorial*(s-r).factorial =
          s.choose r * (((s-r).factorial:ℚ)*r.factorial) by ring,
        show ((k:ℚ)+1-r)^s * s.choose r * (-1)^r =
          s.choose r * (((k:ℚ)+1-r)^s * (-1)^r) by ring,
        mul_div_mul_left _ _ hp]
    _ = 1 := weight_last _ _

private theorem diagonal_reflect (k : ℕ) :
    doubleSum k k = ∑ r ∈ range (k+1+1), ∑ j ∈ range (k+1-r+1), reflected k r j := by
  rw [doubleSum, ← sum_range_reflect, sum_range_succ
    (fun r => ∑ j ∈ range (k+1-r+1), reflected k r j) (k+1)]
  have hend : reflected k (k+1) 0 = 0 := by
    simp [reflected]
  rw [Nat.sub_self, sum_range_one, hend, add_zero, Nat.add_sub_cancel]
  refine sum_congr rfl ?_
  intro r hr
  have h := mem_range_succ_iff.mp hr
  rw [Nat.sub_add_comm h]
  refine sum_congr rfl ?_
  intro j _
  rw [summand, reflected, Nat.sub_sub_self h, Nat.cast_sub h]
  ring

theorem a380179_diagonal (k : ℕ) : a380179 k k = 1 := by
  rw [a380179, diagonal_reflect, regroup (k+1) (reflected k), Nat.choose_succ_self_right]
  simp only [reflected_group, sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

end Kurkov
end SequenceProofs
