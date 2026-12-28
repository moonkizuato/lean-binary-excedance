module

public import SequenceProofs.Permutations

/-!
# The A357990 finite-difference table

The row recursion below is independent of the permutation model. It is
extended from positive columns to all integer arguments, using integer
subtraction. A run of g zero bits contributes z^g, and its preceding one
contributes a further factor of z inside a forward difference.
-/

@[expose] public section

open Finset

namespace SequenceProofs

/-- A053645 removes the leading one-bit. At zero we use the value zero. -/
def low (n : ℕ) : ℕ := n - 2 ^ Nat.log 2 n

/-- A290255 counts the zeros immediately after the first one-bit.
When the remaining word is empty, every lower position is zero. -/
def gap (n : ℕ) : ℕ := Nat.log 2 n - (low n).size

theorem low_smaller {n : ℕ} (h : n ≠ 0) : low n < n :=
  Nat.sub_lt (Nat.pos_of_ne_zero h) (Nat.two_pow_pos _)

/-- A357990 extended to integer columns. -/
def a357990 (n : ℕ) (z : ℤ) : ℤ :=
  if h : n = 0 then 1
  else
    a357990 (low n) (z+1) * (z+1) ^ (gap n + 1) -
    a357990 (low n) z * z ^ (gap n + 1)
termination_by n
decreasing_by all_goals exact low_smaller h

@[simp] theorem a357990_zero (z : ℤ) : a357990 0 z = 1 := by
  rw [a357990, dite_eq_left rfl]

theorem a357990_step {n : ℕ} (hn : n ≠ 0) (z : ℤ) :
    a357990 n z =
      a357990 (low n) (z+1) * (z+1) ^ (gap n + 1) -
      a357990 (low n) z * z ^ (gap n + 1) := by
  rw [a357990, dite_eq_right hn]

/-- All columns of the difference table have an explicit submask formula. -/
theorem a357990_eq_exactPoly (n : ℕ) (z : ℤ) :
    a357990 n z = exactPoly n.size (support n) z := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have hp := Nat.pos_of_ne_zero hn
    have hl : low n < 2 ^ Nat.log 2 n := low_lt hp
    have hu := support_subset (Nat.lt_size_self (low n))
    have hmask : support n = insert (Nat.log 2 n) (support (low n)) := support_decomp hp
    rw [a357990_step hn, ih (low n) (low_smaller hn), ih (low n) (low_smaller hn),
        size_of_pos hp, hmask, exactPoly_top (support_subset hl),
        exactPoly_pad_many hu (Nat.size_le.mpr hl) (z+1),
        exactPoly_pad_many hu (Nat.size_le.mpr hl) z]
    unfold gap
    rw [pow_succ, pow_succ]
    ring

/-- A357990 and A329369 Formula Conjecture 3, for every n. -/
theorem a357990_first_column (n : ℕ) : a357990 n 1 = (a329369 n : ℤ) := by
  rw [a357990_eq_exactPoly, exactPoly_one_support (Nat.lt_size_self n)]

@[simp] theorem a329369_zero : a329369 0 = 1 := by
  have h := a357990_first_column 0
  simp only [a357990_zero] at h
  omega

@[simp] theorem a329369_one : a329369 1 = 1 := by
  have h := a357990_first_column 1
  rw [a357990_step (by decide : 1 ≠ 0)] at h
  have hl : low 1 = 0 := by decide
  have hg : gap 1 = 0 := by decide
  simp [hl, hg] at h
  omega

end SequenceProofs
