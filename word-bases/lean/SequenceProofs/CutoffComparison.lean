module

public import SequenceProofs.WeightBlocks

/-!
# What the inequality in the second A380971 sum changes

The printed direction excludes every weight except the first possible
one. Keeping only that level overcounts strictly from the next row on.
All powers in the statement below use integer exponents over ℚ.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Kurkov

theorem blocks_zero {n k : ℕ} (h : n ≤ k+1) :
    allRows n k = 0 ∧ topRows n k = 0 := by
  induction n generalizing k with
  | zero => simp [allRows, topRows, top]
  | succ n ih =>
    have h1 := ih (by omega : n ≤ k+1)
    have h2 := ih (by omega : n ≤ (k-1)+1)
    have he : (n.choose k : ℤ) = indicator n k := by
      rcases lt_or_eq_of_le (show n ≤ k by omega) with hu | rfl
      · simp [Nat.choose_eq_zero_of_lt hu, indicator, hu.ne]
      · simp [indicator]
    rw [allRows_next, topRows_next, h1.1, h1.2, h2.1, h2.2, he,
      Nat.choose_eq_zero_of_lt (by omega : n < k+1)]
    simp [indicator, show n ≠ k+1 by omega]

theorem blocks_edge (k : ℕ) : allRows (k+2) k = topRows (k+2) k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := blocks_zero (le_refl (k+1+1))
    rw [allRows_next, topRows_next, h.1, h.2, ite_eq_right (Nat.succ_ne_zero k),
      ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, ih,
      Nat.choose_self, Nat.choose_succ_self_right]
    simp only [indicator, Nat.succ_ne_self, ite_false, ite_true, Nat.cast_one, Nat.cast_add]
    ring

theorem forcing_strict {n k : ℕ} (h : k+1 < n) :
    (k:ℤ)*n.choose k < ((k:ℤ)+1)^2*n.choose (k+1) := by
  have h₁ : k * n.choose k < (k+1) * n.choose k :=
    (Nat.mul_lt_mul_right (Nat.choose_pos (by omega : k ≤ n))).mpr (Nat.lt_succ_self _)
  have h₂ : n.choose k ≤ n.choose (k+1)*(k+1) := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : k * n.choose k < (k+1)^2 * n.choose (k+1) := by
    exact h₁.trans_le ((Nat.mul_le_mul_left (k+1) h₂).trans_eq (by ring))
  exact_mod_cast h₃

theorem blocks_compare (n k : ℕ) :
    allRows n k ≤ topRows n k ∧ (k+2 < n → allRows n k < topRows n k) := by
  induction n generalizing k with
  | zero => rw [(blocks_zero (Nat.zero_le _)).1, (blocks_zero (Nat.zero_le _)).2]; simp
  | succ n ih =>
    rcases lt_trichotomy (k+1) n with h|h|h
    · suffices he : allRows (n+1) k < topRows (n+1) k from ⟨he.le, fun _ => he⟩
      rw [allRows_next, topRows_next, indicator, indicator,
        ite_eq_right (by omega : n ≠ k), ite_eq_right h.ne', sub_zero, mul_zero, add_zero]
      apply add_lt_add_of_le_of_lt _ (forcing_strict h)
      apply add_le_add (mul_le_mul_of_nonneg_left (ih k).1 (by omega))
      split
      · exact le_refl _
      · exact (ih _).1
    · subst n
      rw [blocks_edge k]
      exact ⟨le_refl _, fun ht => by omega⟩
    · have h0 := blocks_zero (by omega : n+1 ≤ k+1)
      rw [h0.1, h0.2]
      exact ⟨le_refl _, fun ht => by omega⟩

def term (i k : ℕ) : ℚ :=
  (T i (k+1) : ℚ) * (-1:ℚ)^((wt i:ℤ) - k + 1)

theorem term_eq (i k : ℕ) : term i k = (D i k : ℚ) := by
  rcases lt_or_ge k (wt i) with h|h
  · rw [term, D_printed h, show (wt i:ℤ) - k + 1 = (↑(wt i-(k+1) : ℕ) : ℤ) + (2:ℕ) by omega,
      zpow_add₀ (by decide : (-1:ℚ) ≠ 0), zpow_natCast, zpow_natCast,
      show (-1:ℚ)^2 = 1 by decide, mul_one]
    push_cast
    rfl
  · rw [term, T_above (by omega : wt i < k+1), D_above h]
    simp

def secondPrinted (n k : ℕ) : ℚ :=
  ∑ i ∈ range (2^(n+1)), if wt i ≤ k+1 then term i k else 0

def secondCorrected (n k : ℕ) : ℚ :=
  ∑ i ∈ range (2^(n+1)), if k+1 ≤ wt i then term i k else 0

theorem second_printed_eq (n k : ℕ) : secondPrinted n k = (topRows (n+1) k : ℚ) := by
  rw [secondPrinted, topRows, Int.cast_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [term_eq, top]
  rcases lt_trichotomy (wt i) (k+1) with h|h|h
  · rw [D_above (by omega : wt i ≤ k), ite_eq_left h.le, ite_eq_right h.ne]
  · rw [ite_eq_left h.le, ite_eq_left h, D_printed (by omega : k < wt i), h]
    simp
  · rw [ite_eq_right h.not_ge, ite_eq_right h.ne', Int.cast_zero]

theorem second_corrected_eq (n k : ℕ) : secondCorrected n k = (allRows (n+1) k : ℚ) := by
  rw [secondCorrected, allRows, Int.cast_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [term_eq]
  split
  · rfl
  · rename_i h
    rw [D_above (by omega : wt i ≤ k), Int.cast_zero]

theorem second_overestimate {n k : ℕ} (h : k+1 < n) :
    secondCorrected n k < secondPrinted n k := by
  rw [second_corrected_eq, second_printed_eq]
  exact_mod_cast (blocks_compare (n+1) k).2 (by omega)

end Kurkov
end SequenceProofs
