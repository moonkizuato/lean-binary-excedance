module

public import SequenceProofs.MirrorWords

/-!
# An exact pairing for two arbitrary binary words

With diagonal weights i!(i+1)!, the zero and one updates are adjoints.
This yields a positive sum for a concatenation, including when the
second word has leading zeros. No square roots are needed.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Mirror

open Tags

def scale (i : ℕ) : ℕ := i.factorial * (i+1).factorial

@[simp] theorem scale_zero : scale 0 = 1 := rfl

theorem scale_pos (i : ℕ) : 0 < scale i :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem scale_step (i : ℕ) :
    scale (i+1) = (i+1)*(i+2)*scale i := by
  rw [scale, scale, Nat.factorial_succ (i+1), Nat.factorial_succ i]
  ring

def pairing (b : ℕ) (v u : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (b+1), scale i * v i * u i

theorem pairing_comm (b : ℕ) (v u : ℕ → ℕ) :
    pairing b v u = pairing b u v := by
  unfold pairing
  exact sum_congr rfl fun i _ => by ring

theorem pairing_zero (b : ℕ) (v : ℕ → ℕ) : pairing b v (row 0) = v 0 := by
  simp [pairing, row_zero]

/-- The boundary term of the finite sum is v(b) times u(b+1).
At least one of these factors is zero in every application below. -/
theorem adjoint {b : ℕ} {v u : ℕ → ℕ} (h : v b * u (b+1) = 0) :
    pairing b (addOne v) u = pairing b v (addZero u) := by
  let diag := fun i => scale i * (i+1) * v i * u i
  let cross := fun i => scale (i+1) * v i * u (i+1)
  have hr : pairing b v (addZero u) =
      (∑ i ∈ range (b+1), diag i) + ∑ i ∈ range (b+1), cross i := by
    rw [pairing, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    simp only [addZero, addOne, diag, cross, scale_step]
    ring
  have hz : cross b = 0 := by simp [cross, mul_assoc, h]
  rw [hr, sum_range_succ cross, hz, add_zero, pairing, sum_range_succ', sum_range_succ' diag]
  rw [add_right_comm _ (diag 0), ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl ?_
    intro i _
    simp only [diag, cross, addOne]
    ring

theorem travel_pair {b w : ℕ} (hw : w ≤ b) (n : ℕ) (v : ℕ → ℕ) :
    travel w n v 0 = pairing b v (row (dualBits w n)) := by
  induction w generalizing v with
  | zero => rw [travel, dualBits, pairing_zero]
  | succ w ih =>
    rw [travel_first, ih (by omega), dual_succ]
    have bound := dual_weight w n
    rcases Nat.mod_two_eq_zero_or_one (n / 2^w) with h|h
    · rw [h, Nat.sub_zero, row_odd_eq, step, ite_eq_right (by decide : ¬ 0 = 1),
        pairing_comm, ← adjoint, pairing_comm]
      rw [row_vanish (by omega : wt (dualBits w n) < b), zero_mul]
    · rw [h, Nat.sub_self, add_zero, step, ite_eq_left rfl,
        show row (2 * dualBits w n) = addZero (row (dualBits w n)) by
          funext k; rw [row_even]; rfl]
      apply adjoint
      rw [row_vanish (by omega : wt (dualBits w n) < b+1), mul_zero]

theorem concatenation {b w n : ℕ} (hw : w ≤ b) (hn : n < 2^w) (x : ℕ) :
    a329369 (2^w*x+n) = pairing b (row x) (row (dualBits w n)) := by
  rw [← row_first, ← travel_append w x hn, travel_pair hw]

/-- This uses the permutation count on the left, without defining it
by the sum. The truncation can have any width covering y. -/
theorem splice_eq {b : ℕ} (x y : ℕ) (hy : y.size ≤ b) :
    a329369 (splice x y) = pairing b (row x) (row y) := by
  rw [splice, concatenation hy (dual_lt _ _), dual_twice (Nat.lt_size_self _)]

theorem splice_comm (x y : ℕ) : a329369 (splice x y) = a329369 (splice y x) := by
  rw [splice_eq x y (le_max_right x.size y.size),
    splice_eq y x (le_max_left x.size y.size), pairing_comm]

/-- The Gram identity stated directly with the normalized OEIS table. -/
theorem a379817_splice (x y : ℕ) :
    (a329369 (splice x y) : ℚ) =
      ∑ i ∈ range (y.size+1),
        (i.factorial : ℚ)*(i+1).factorial * a379817 x i * a379817 y i := by
  rw [splice_eq x y (le_refl _), pairing, Nat.cast_sum]
  simp only [a379817_eq_row, scale, Nat.cast_mul]

end Mirror
end SequenceProofs
