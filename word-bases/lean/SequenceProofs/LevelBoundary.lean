module

public import SequenceProofs.LeadingBlocks

/-!
# Is the zero diagonal needed in the level recurrence?

The recurrence for k < n reads a diagonal value when k = n-1.
A single family of binary words, a run of ones followed by one zero,
already forces every positive diagonal entry of W to vanish.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Blocks

open Polynomial RowPoly

/-- W without a diagonal convention. The first level has no predecessor. -/
structure Interior (w : ℕ → ℕ → ℕ → ℤ) : Prop where
  bottom : ∀ n k, w n k 0 = 0
  corner : ∀ m, w 0 0 (m+1) = 1
  step : ∀ n k m, k ≤ n →
    w (n+1) k (m+1) = (k + (m : ℤ) + 1) * w n k (m+1) +
      ((n : ℤ)+1-k) * (if k = 0 then 0 else w n (k-1) (m+1)) + w (n+1) k m

/-- The polynomial p(s,s-1) at empty suffix, with s = r+1. -/
noncomputable def near (w : ℕ → ℕ → ℕ → ℤ) (r : ℕ) : ℤ[X] :=
  ∑ q ∈ range (r+1), C (w (r+1-q) (r-q) (q+1)) * X^(q+1)

/-- Specialization of Formula 3 to g = 1 and t = 0. -/
def SingleZero (w : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ r : ℕ, R (2*(2^(r+1)-1)) = C ((r:ℤ)+2) * X^(r+2) + near w r

theorem W_single : SingleZero W := by
  intro r
  have he : near W r = P (r+1) r := (P_sum (Nat.le_succ r)).symm
  have hd := delta_P (r+1) r
  rw [P_last, Nat.cast_succ, show (r:ℤ)+1-r = 1 by ring, map_one, one_mul] at hd
  rw [he, R_even, R_ones]
  exact hd

theorem near_coeff (w : ℕ → ℕ → ℕ → ℤ) (n m : ℕ) :
    (near w (n+m)).coeff (m+1) = w (n+1) n (m+1) := by
  rw [near, finsetSum_coeff, sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl, Nat.add_sub_cancel,
      show n+m+1-m = n+1 by omega]
  intro j _ h
  rw [coeff_C_mul_X_pow, ite_eq_right (by omega : m+1 ≠ j+1)]

theorem near_unique {w : ℕ → ℕ → ℕ → ℤ} (hw : Interior w) (h : SingleZero w)
    (n m : ℕ) : w (n+1) n m = W (n+1) n m := by
  cases m with
  | zero => rw [hw.bottom]; rfl
  | succ m =>
    have he : near w (n+m) = near W (n+m) :=
      add_left_cancel ((h (n+m)).symm.trans (W_single (n+m)))
    rw [← near_coeff w n m, he, near_coeff]

/-- The diagonal convention is equivalent to just the one-zero tests. -/
theorem diagonal_iff_single {w : ℕ → ℕ → ℕ → ℤ} (hw : Interior w) :
    (∀ n m, w (n+1) (n+1) (m+1) = 0) ↔ SingleZero w := by
  constructor
  · intro hd r
    have h : LevelRules w := ⟨hw.bottom, hw.corner, hd, hw.step⟩
    have hn : near w r = near W r := by
      refine sum_congr rfl ?_
      intro q _
      rw [W_unique h (r+1-q) (r-q) (q+1) (by omega)]
    rw [hn, W_single r]
  · intro h n m
    have he := hw.step (n+1) (n+1) m (le_refl _)
    rw [near_unique hw h (n+1), near_unique hw h (n+1),
      ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, near_unique hw h n,
      W_step (n+1) (n+1) m, W_diagonal, ite_eq_right (Nat.succ_ne_zero n),
      Nat.add_sub_cancel, mul_zero] at he
    have hp : ((n+1:ℕ):ℤ) + m + 1 ≠ 0 := by omega
    exact (mul_eq_zero.mp (add_right_cancel (add_right_cancel he)).symm).resolve_left hp

/-- Replace the level array by an arbitrary candidate in the block rule. -/
noncomputable def pieceWith (w : ℕ → ℕ → ℕ → ℤ) (s t k : ℕ) : ℤ[X] :=
  if k = s then R (joined s t)
  else ∑ q ∈ range (k+1), C (w (s-q) (k-q) (q+1)) * R (joined q t)

noncomputable def rhsWith (w : ℕ → ℕ → ℕ → ℤ) (s g t : ℕ) : ℤ[X] :=
  ∑ i ∈ range (s+1), pieceWith w s t (s-i) * C (diff (s+1) i g)

theorem rhsWith_single (w : ℕ → ℕ → ℕ → ℤ) (r : ℕ) :
    rhsWith w (r+1) 1 0 = C ((r:ℤ)+2) * X^(r+2) + near w r := by
  have hd (x : ℤ) (i : ℕ) : diff x (i+2) 1 = 0 := by
    rw [show 1 = 0+1 by rfl, diff_power x (i+1) 0, diff_constant, diff_constant]
    ring
  have he (x : ℤ) : diff x 1 1 = 1 := by simp [diff]
  have hp : pieceWith w (r+1) 0 r = near w r := by
    simp [pieceWith, joined, R_ones, near]
  rw [rhsWith, sum_range_succ', sum_range_succ' _ r]
  simp only [hd, map_zero, mul_zero, sum_const_zero, zero_add, Nat.add_sub_cancel, hp, he,
    map_one, mul_one, Nat.sub_zero, diff_zero, pow_one]
  simp only [pieceWith, ite_true, joined, Nat.size_zero, pow_zero, one_mul, Nat.add_zero,
    R_ones, Nat.cast_succ]
  rw [add_comm, mul_comm, add_assoc]
  rfl

/-- An exact equivalence for the entire positive-run family. The right
diagonal is both sufficient and necessary, given only the interior rule. -/
theorem block_iff_diagonal {w : ℕ → ℕ → ℕ → ℤ} (hw : Interior w) :
    (∀ s g t, 0 < s → 0 < g → R (block s g t) = rhsWith w s g t) ↔
      (∀ n m, w (n+1) (n+1) (m+1) = 0) := by
  constructor
  · intro h
    apply (diagonal_iff_single hw).mpr
    intro r
    have ha := h (r+1) 1 0 (Nat.succ_pos r) (by decide)
    rw [rhsWith_single] at ha
    simpa only [block, Nat.size_zero, pow_zero, one_mul, Nat.add_zero, pow_one] using ha
  · intro hd s g t _ _
    have hl : LevelRules w := ⟨hw.bottom,hw.corner,hd,hw.step⟩
    rw [leading_block, combine, rhsWith]
    refine sum_congr rfl ?_
    intro i hi
    have hp : piece R s t (s-i) = pieceWith w s t (s-i) := by
      rw [piece, pieceWith]
      split
      · rfl
      · refine sum_congr rfl ?_
        intro q _
        rw [L, W_unique hl (s-q) (s-i-q) (q+1) (by omega)]
    rw [hp, diff_sum]
    congr 2
    refine sum_congr rfl ?_
    intro j hj
    have h := (mem_range_succ_iff.mp hj).trans (mem_range_succ_iff.mp hi)
    rw [Nat.cast_succ, Nat.cast_sub h, show (s:ℤ)+1-j = s-j+1 by ring]
    ring

end Blocks
end SequenceProofs
