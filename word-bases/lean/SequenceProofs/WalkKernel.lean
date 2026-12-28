module

public import SequenceProofs.RisingExpansion
public import SequenceProofs.PowerDifferences
public import SequenceProofs.A379817

/-!
# A kernel for a run of ones

Normalize the j-th backward difference of the p-th power by j!.
The resulting row computes p successive Stirling updates on any
starting vector whose zeroth entry vanishes.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace RisingRows

open Blocks

def weight (i j p : ℕ) : ℚ := (diff i j p : ℚ) / j.factorial

@[simp] theorem weight_zero (i p : ℕ) : weight i 0 p = (i:ℚ)^p := by
  simp [weight]

theorem weight_step (i j p : ℕ) :
    weight i (j+1) (p+1) = ((i:ℚ)-(j+1)) * weight i (j+1) p + weight i j p := by
  rw [weight, weight, weight, diff_power, Nat.factorial_succ]
  push_cast
  have h' : (j:ℚ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [add_div, mul_div_mul_left _ _ h', mul_div_assoc, sub_sub]

theorem weight_above {p j : ℕ} (h : p < j) (i : ℕ) : weight i j p = 0 := by
  induction p generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [weight]
  | succ p ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [weight_step, ih (by omega : p < j+1), ih (by omega : p < j), mul_zero, add_zero]

@[simp] theorem weight_last (i p : ℕ) : weight i p p = 1 := by
  induction p with
  | zero => simp
  | succ p ih => rw [weight_step, weight_above (Nat.lt_succ_self _) i, ih, mul_zero, zero_add]

theorem weight_sum (i j p : ℕ) :
    weight i j p =
      (∑ k ∈ range (j+1), ((i:ℚ)-k)^p * j.choose k * (-1)^k) / (j.factorial:ℚ) := by
  rw [weight, diff_sum, Int.cast_sum]
  congr 1
  refine sum_congr rfl ?_
  intro k _
  push_cast
  ring

def update (f : ℕ → ℚ) (i : ℕ) : ℚ := i * f i + f (i-1)

def walk (p i : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (p+1), weight i j p * f (i-j)

theorem cast_sub_mul (f : ℕ → ℚ) (hf : f 0 = 0) (i j : ℕ) :
    ((i-j : ℕ) : ℚ) * f (i-j) = ((i:ℚ)-j)*f (i-j) := by
  by_cases h : j ≤ i
  · rw [Nat.cast_sub h]
  · simp [show i-j = 0 by omega, hf]

theorem walk_step (p i : ℕ) {f : ℕ → ℚ} (hf : f 0 = 0) :
    walk (p+1) i f = walk p i (update f) := by
  let u (j : ℕ) := weight i j p * ((i:ℚ)-j) * f (i-j)
  let v (j : ℕ) := weight i j p * f (i-(j+1))
  calc
    _ = (∑ j ∈ range (p+1), (u (j+1) + v j)) + u 0 := by
      rw [walk, sum_range_succ']
      congr 1
      · refine sum_congr rfl ?_
        intro j _
        unfold u v
        rw [weight_step, Nat.cast_succ]
        ring
      · simp [u, pow_succ]
    _ = (∑ j ∈ range (p+1), u j) + ∑ j ∈ range (p+1), v j := by
      rw [sum_add_distrib, add_right_comm, ← sum_range_succ', sum_range_succ u (p+1)]
      simp [u, weight_above (Nat.lt_succ_self _)]
    _ = _ := by
      rw [← sum_add_distrib, walk]
      refine sum_congr rfl ?_
      intro j _
      unfold u v update
      rw [cast_sub_mul f hf, Nat.sub_sub]
      ring

/-- Append exactly p ones to n. -/
def appendOnes (n p : ℕ) : ℕ := 2^p*(n+1)-1

theorem append_succ (n p : ℕ) : appendOnes n (p+1) = appendOnes (2*n+1) p := by
  rw [appendOnes, appendOnes, pow_succ, mul_assoc, show 2*(n+1) = 2*n+1+1 by omega]

theorem wt_append (n p : ℕ) : wt (appendOnes n p) = wt n + p := by
  induction p generalizing n with
  | zero => simp [appendOnes]
  | succ p ih => rw [append_succ, ih, wt_odd]; omega

theorem B_append (n p i : ℕ) :
    (B (appendOnes n p) i : ℚ) = walk p i (fun r => B n r) := by
  induction p generalizing n with
  | zero => simp [appendOnes, walk]
  | succ p ih =>
    rw [append_succ, ih, walk_step p i (f := fun r => B n r) (by simp)]
    simp [B_odd]
    rfl

theorem stirling_walk (s p i : ℕ) :
    (Nat.stirlingSecond (s+1+p) i : ℚ) =
      walk p i (fun r => Nat.stirlingSecond (s+1) r) := by
  have h := B_append (2^s-1) p i
  rw [appendOnes, Nat.sub_add_cancel (Nat.two_pow_pos _), ← pow_add, B_ones,
      show p+s+1 = s+1+p by omega] at h
  simpa only [B_ones] using h

end RisingRows
end SequenceProofs
