module

public import SequenceProofs.PrefixDivisor
public import SequenceProofs.DyadicSum

/-!
# Column sums for A379817 and coefficient sums for A329369 (10)

Multiply column k by k! to keep Pascal's rule integral. A single split
into even and odd words then gives both sums for arbitrary widths.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Mirror

theorem scaled_pascal (w k : ℕ) :
    (k+1) * (w.factorial * (w+1).choose (k+1)) +
      (k+2) * (w.factorial * (w+1).choose (k+2)) =
      (w+1).factorial * (w+1).choose (k+1) := by
  calc
    _ = w.factorial * ((w+1).choose (k+1) * (k+1) +
      (w+1).choose (k+2) * (k+2)) := by ring
    _ = _ := by
      rw [← Nat.add_one_mul_choose_eq w k, ← Nat.add_one_mul_choose_eq w (k+1),
        Nat.choose_succ_succ, Nat.factorial_succ]
      ring

theorem next_odd (w k : ℕ)
    (h : ∀ j, j.factorial * (∑ n ∈ range (2^w), row n j) =
      w.factorial * (w+1).choose (j+1)) :
    (k+1).factorial * (∑ n ∈ range (2^w), row (2*n+1) (k+1)) =
      (w+1).factorial * (w+1).choose (k+1) := by
  rw [← scaled_pascal, ← h, ← h]
  simp only [row_odd_succ, sum_add_distrib, ← mul_sum, Nat.factorial_succ k]
  ring

theorem row_sum (w k : ℕ) :
    k.factorial * (∑ n ∈ range (2^w), row n k) =
      w.factorial * (w+1).choose (k+1) := by
  induction w generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 0+1 < k+1+1)]
      simp
  | succ w ih =>
    have even (j : ℕ) : j.factorial * (∑ n ∈ range (2^w), row (2*n) j) =
        (w+1).factorial * (w+1).choose (j+1) := by
      rw [← next_odd w j ih, Nat.factorial_succ j]
      simp only [row_even_odd, ← mul_sum]
      ring
    have odd (j : ℕ) : j.factorial * (∑ n ∈ range (2^w), row (2*n+1) j) =
        (w+1).factorial * (w+1).choose j := by
      cases j with
      | zero =>
        simp only [row_odd_zero, ih 0, Nat.choose_zero_right, Nat.zero_add, Nat.choose_one_right,
          Nat.factorial_succ w]
        ring
      | succ j => exact next_odd w j ih
    rw [pow_succ', split_pairs, mul_add, even k, odd k, Nat.choose_succ_succ (w+1) k]
    ring

/-- Directly in terms of the normalized table. -/
theorem a379817_column_sum (w k : ℕ) :
    (k.factorial : ℚ) * (∑ n ∈ range (2^w), a379817 n k) =
      (w.factorial : ℚ) * (w+1).choose (k+1) := by
  simp only [a379817_eq_row]
  exact_mod_cast row_sum w k

theorem dual_sum (w : ℕ) (f : ℕ → ℕ) :
    (∑ t ∈ range (2^w), f (dualBits w t)) = ∑ y ∈ range (2^w), f y := by
  refine sum_nbij' (dualBits w) (dualBits w) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_range.mpr (dual_lt _ _)
  · exact fun _ _ => mem_range.mpr (dual_lt _ _)
  · exact fun _ h => dual_twice (mem_range.mp h)
  · exact fun _ h => dual_twice (mem_range.mp h)
  · exact fun _ _ => rfl

end Mirror

namespace Tags

open Mirror

theorem cut_total {q : ℕ} (hq : 0 < q) (w : ℕ) :
    (∑ t ∈ range (2^w), cutValue q w t) =
      (w+1).factorial * w.choose (wt q-1) * a284005 (q/2) := by
  calc
    _ = unitFactor q * (∑ t ∈ range (2^w), row (dualBits w t) (wt q-1)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ ht => cutValue_eq hq (mem_range.mp ht)
    _ = _ := by
      rw [dual_sum w (fun y => row y (wt q-1)), unitFactor]
      have e : ∃ h, wt q = h+1 := ⟨wt q - 1, Nat.sub_add_cancel (wt_pos hq) |>.symm⟩
      obtain ⟨h, hh⟩ := e
      rw [hh, Nat.add_sub_cancel, Nat.factorial_succ h, Nat.factorial_succ w]
      calc
        _ = a284005 (q/2) * (h+1) *
            (h.factorial * ∑ y ∈ range (2^w), row y h) := by ring
        _ = a284005 (q/2) * w.factorial * ((w+1).choose (h+1) * (h+1)) := by
          rw [row_sum]; ring
        _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ring

/-- Total of one fixed monomial over all suffixes of length w. -/
theorem tagged_block_sum {q : ℕ} (hq : 0 < q) (w : ℕ) :
    (∑ t ∈ range (2^w), (b (2^w*q+t) (wt (2^w*q+t))).coeff (q/2)) =
      ((w+1).factorial : ℚ) * w.choose (wt q-1) * a284005 (q/2) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (cut_total hq w)
  simp only [Nat.cast_sum, Nat.cast_mul] at h
  rw [← h]
  exact sum_congr rfl fun _ ht => (cutValue_spec hq (mem_range.mp ht)).symm

end Tags
end SequenceProofs
