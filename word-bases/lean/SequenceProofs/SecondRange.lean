module

public import SequenceProofs.CutoffComparison
public import SequenceProofs.TriangleRecurrence

/-!
# Both the repair and the exact printed range of the second A380971 sum

The boundary correction at k = n is one. It drops out on the source
range, but keeping it in the induction makes the two recurrences agree.
-/

@[expose] public section

namespace SequenceProofs
namespace Kurkov

private theorem first_column_sum (n : ℕ) : (allRows (n+1) 0 : ℚ) + indicator n 0 = 1 := by
  induction n with
  | zero => rw [(blocks_zero (le_refl _)).1]; simp [indicator]
  | succ n ih =>
    rw [allRows_next (n+1) 0]
    have h : indicator (n+1) 1 = indicator n 0 := by simp [indicator]
    have hz : indicator (n+1) 0 = 0 := by simp [indicator]
    simpa [h, hz] using ih

theorem a380179_signed {n k : ℕ} (hk : k ≤ n) :
    a380179 n k = (allRows (n+1) k : ℚ) + indicator n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    rw [this, a380179_first, first_column_sum]
  | succ n ih =>
    rcases lt_or_eq_of_le hk with h | h
    · cases k with
      | zero => rw [a380179_first, first_column_sum]
      | succ k =>
        have ha : k+1 ≤ n := by omega
        have h0 : indicator n k = 0 := by simp [indicator, show n ≠ k by omega]
        have h1 : indicator (n+1) (k+1) = 0 := by simp [indicator, show n ≠ k by omega]
        have h2 : indicator (n+1) (k+1+1) = indicator n (k+1) := by simp [indicator]
        rw [a380179_next ha, ih ha, ih (by omega : k ≤ n),
          allRows_next (n+1) (k+1), h1, h0, h2, ite_eq_right (Nat.succ_ne_zero k),
          Nat.add_sub_cancel]
        push_cast
        ring
    · subst k
      rw [a380179_diagonal, (blocks_zero (le_refl _)).1]
      simp [indicator]

/-- Reverse the printed filter, retaining the source integer exponent. -/
theorem a380971_second_corrected {n k : ℕ} (hk : k < n) :
    a380179 n k = secondCorrected n k := by
  rw [a380179_signed hk.le, second_corrected_eq, indicator, ite_eq_right hk.ne']
  simp

theorem second_strict {n k : ℕ} (h : k+1 < n) :
    a380179 n k < secondPrinted n k :=
  (a380971_second_corrected (by omega : k < n)).trans_lt (second_overestimate h)

/-- The original second formula is valid exactly on the final allowed column. -/
theorem a380971_second_iff {n k : ℕ} (h : k < n) :
    a380179 n k = secondPrinted n k ↔ n = k+1 := by
  constructor
  · intro he
    by_contra hn
    exact (second_strict (by omega : k+1 < n)).ne he
  · rintro rfl
    rw [a380971_second_corrected h, second_corrected_eq, second_printed_eq, blocks_edge]

theorem second_witness : a380179 2 0 = 1 ∧ secondPrinted 2 0 = 3 := by
  rw [a380179_first, second_printed_eq]
  have h : topRows 3 0 = 3 := by decide
  rw [h]
  simp

end Kurkov
end SequenceProofs
