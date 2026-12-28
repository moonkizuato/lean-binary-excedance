module

public import SequenceProofs.Correction
public import SequenceProofs.ZeroBits

/-!
# Exact scope of the uncorrected formula for a suffix that fits

The leading-bit identity has only positive coefficients. In particular
the right side never vanishes for positive k, so the correction factor
cannot be ignored when the input has been padded.
-/

@[expose] public section

open Finset

namespace SequenceProofs

theorem exactPoly_pos {w : ℕ} {s : Finset ℕ} (hs : s ⊆ range w)
    {z : ℤ} (hz : 0 < z) : 0 < exactPoly w s z := by
  induction w generalizing s with
  | zero =>
    have he : s = ∅ := by simpa using hs
    simp [he]
  | succ w ih =>
    by_cases hw : w ∈ s
    · have ht : s.erase w ⊆ range w := by
        intro i hi
        obtain ⟨hne,hin⟩ := mem_erase.mp hi
        exact mem_range.mpr (lt_of_le_of_ne (mem_range_succ_iff.mp (hs hin)) hne)
      rw [← insert_erase hw, exactPoly_top ht, leading_identity ht]
      apply add_pos_of_pos_of_nonneg
      · exact mul_pos (by omega) (ih ht)
      · refine sum_nonneg ?_
        intro i hi
        exact (ih (insert_subset_iff.mpr ⟨(mem_sdiff.mp hi).1, ht⟩)).le
    · have ht : s ⊆ range w := by
        intro i hi
        exact mem_range.mpr (lt_of_le_of_ne (mem_range_succ_iff.mp (hs hi))
          (by intro h; exact hw (h ▸ hi)))
      rw [exactPoly_pad ht]
      exact mul_pos hz (ih ht)

theorem a357990_pos (n : ℕ) {z : ℤ} (hz : 0 < z) : 0 < a357990 n z := by
  rw [a357990_eq_exactPoly]
  exact exactPoly_pos (support_subset (Nat.lt_size_self n)) hz

namespace RowPoly

theorem rhs5_pos (n m q : ℕ) {k : ℕ} (hk : 0 < k) : 0 < rhs5 n k m q := by
  exact mul_pos (by exact_mod_cast Nat.factorial_pos k) (a357990_pos _ (by omega))

/-- Classification for a suffix q that fits in m bits. A nonempty prefix,
a unit parameter, or a suffix using all m bits is necessary and sufficient. -/
theorem a373183_iff_of_fits (n : ℕ) {k m q : ℕ} (hk : 0 < k) (hq : q < 2^m) :
    lhs5 n k m q = rhs5 n k m q ↔ 0 < n ∨ k = 1 ∨ q.size = m := by
  by_cases hn : 0 < n
  · simp only [a373183_positive_prefix hn hk hq, hn, true_or]
  have he : n = 0 := by omega
  subst n
  rw [a373183_corrected5 0 hk hq]
  simp only [Nat.size_zero, mul_zero, zero_add, lt_self_iff_false, false_or]
  constructor
  · intro h
    have hp := mul_right_cancel₀ (rhs5_pos 0 m q hk).ne' (h.trans (one_mul _).symm)
    by_cases hk1 : k = 1
    · exact Or.inl hk1
    right
    have := Nat.size_le.mpr hq
    by_contra hnq
    have hv := one_lt_pow₀ (by omega : (1:ℤ) < k) (by omega : m-q.size ≠ 0)
    exact hv.ne' hp
  · rintro (rfl | heq)
    · simp
    · simp [heq]

end RowPoly
end SequenceProofs
