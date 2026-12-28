module

public import SequenceProofs.Binary

/-!
# Backward differences of powers

At a fixed integer x the i-th backward difference of x^g satisfies
a two-term recurrence as g varies. Its coefficients will match those
for the level-triangle polynomials, in the opposite order.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Blocks

def diff (x : ℤ) : ℕ → ℕ → ℤ
  | 0, g => x^g
  | i+1, g => diff x i g - diff (x-1) i g

@[simp] theorem diff_zero (x : ℤ) (g : ℕ) : diff x 0 g = x^g := rfl

@[simp] theorem diff_constant (x : ℤ) (i : ℕ) : diff x (i+1) 0 = 0 := by
  induction i generalizing x with
  | zero => simp [diff]
  | succ i ih => rw [diff, ih, ih, sub_self]

theorem diff_power (x : ℤ) (i g : ℕ) :
    diff x (i+1) (g+1) =
      (x-i-1) * diff x (i+1) g + (i+1 : ℤ) * diff x i g := by
  induction i generalizing x with
  | zero =>
    simp only [diff, Nat.cast_zero, pow_succ]
    ring
  | succ i ih =>
    have hs : diff x (i+1+1) g = diff x (i+1) g - diff (x-1) (i+1) g := rfl
    rw [diff, ih, ih, hs, Nat.cast_succ]
    have he := show diff x (i+1) g = diff x i g - diff (x-1) i g from rfl
    rw [he]
    ring

/-- The explicit binomial sum in both formulas, including order zero. -/
theorem diff_sum (x : ℤ) (i g : ℕ) :
    diff x i g = ∑ j ∈ range (i+1),
      (i.choose j : ℤ) * (x-j)^g * (-1)^j := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [diff, ih x, ih (x-1)]
    let f (a : ℤ) (j : ℕ) := (i.choose j : ℤ) * (a-j)^g * (-1)^j
    have hh : (∑ j ∈ range (i+1+1), ((i+1).choose j : ℤ) * (x-j)^g * (-1)^j) =
        (∑ j ∈ range (i+1), (f x (j+1) - f (x-1) j)) + f x 0 := by
      rw [sum_range_succ']
      congr 1
      · refine sum_congr rfl ?_
        intro j _
        dsimp only [f]
        rw [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_succ, pow_succ,
          show x-((j:ℤ)+1) = x-1-j by ring]
        ring
      · simp [f]
    rw [hh, sum_sub_distrib]
    have h : (∑ j ∈ range (i+1), f x (j+1)) + f x 0 =
        ∑ j ∈ range (i+1), f x j := by
      rw [← sum_range_succ', sum_range_succ]
      simp [f]
    change (∑ j ∈ range (i+1), f x j) - (∑ j ∈ range (i+1), f (x-1) j) = _
    rw [← h]
    ring

end Blocks
end SequenceProofs
