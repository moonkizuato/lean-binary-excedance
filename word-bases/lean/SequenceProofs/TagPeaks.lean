module

public import SequenceProofs.TagShape

/-!
# Location and multiplicity of the largest nonzero coefficient

The center of a weak descent cannot lie in the initial doubling segment.
After the first weak descent, all remaining steps inside the support are
strict descents. This excludes a plateau of length three.
-/

@[expose] public section

namespace SequenceProofs
namespace Tags

private theorem last_drop (n : ℕ) : c n (z n + 1) ≤ c n (z n) := by
  rw [c_vanish (Nat.lt_succ_self _)]
  exact (c_positive (le_refl _)).le

theorem has_drop (n : ℕ) : ∃ i, c n (i+1) ≤ c n i :=
  ⟨z n, last_drop n⟩

/-- First index at which the following coefficient does not increase. -/
noncomputable def peak (n : ℕ) := Nat.find (has_drop n)

theorem peak_le (n : ℕ) : peak n ≤ z n :=
  Nat.find_min' (has_drop n) (last_drop n)

theorem peak_pos (n : ℕ) : 0 < c n (peak n) := c_positive (peak_le n)

theorem peak_drop (n : ℕ) : c n (peak n+1) ≤ c n (peak n) :=
  Nat.find_spec (has_drop n)

theorem before_peak {n i : ℕ} (h : i < peak n) : c n i < c n (i+1) :=
  lt_of_not_ge (Nat.find_min (has_drop n) h)

theorem gap_le_peak (n : ℕ) : gap n ≤ peak n := by
  by_cases hz : n = 0
  · simp [hz, gap]
  have hn := Nat.pos_of_ne_zero hz
  by_contra! h
  have step := peak_drop n
  rw [initial_doubling hn h, two_mul] at step
  exact (not_lt_of_ge step) (lt_add_of_pos_left _ (peak_pos n))

private theorem later_drop {n i : ℕ} (h : peak n ≤ i) (hi : i+1 ≤ z n)
    (hd : c n (i+1) ≤ c n i) : c n (i+2) < c n (i+1) := by
  have hs := (c_strict_iff hi).mpr ((gap_le_peak n).trans (by omega))
  apply lt_of_mul_lt_mul_left _ (c_positive (by omega : i ≤ z n)).le
  exact hs.trans_le (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hd (c_positive hi).le)

theorem after_peak_le {n i : ℕ} (h : peak n ≤ i) : c n (i+1) ≤ c n i := by
  induction i, h using Nat.le_induction with
  | base => exact peak_drop n
  | succ i h ih =>
    by_cases hi : i+1 ≤ z n
    · exact (later_drop h hi ih).le
    · rw [c_vanish (by omega : z n < i+1+1), c_vanish (by omega : z n < i+1)]

theorem after_peak {n i : ℕ} (h : peak n < i) (hi : i ≤ z n) :
    c n (i+1) < c n i := by
  cases i with
  | zero => omega
  | succ i =>
    have h' : peak n ≤ i := by omega
    exact later_drop h' hi (after_peak_le h')

theorem increasing_to_peak {n i j : ℕ} (hij : i < j) (hj : j ≤ peak n) :
    c n i < c n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have he := before_peak (show j < peak n by omega)
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h|rfl
    · exact (ih h (by omega)).trans he
    · exact he

theorem decreasing_from_peak {n i j : ℕ} (hi : peak n ≤ i) (hij : i ≤ j) :
    c n j ≤ c n i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j h ih => exact (after_peak_le (hi.trans h)).trans ih

theorem peak_max (n j : ℕ) : c n j ≤ c n (peak n) := by
  rcases lt_or_ge j (peak n) with h|h
  · exact (increasing_to_peak h (le_refl _)).le
  · exact decreasing_from_peak (le_refl _) h

/-- Exact set of maximizers. All other coefficients are strictly smaller,
even if we continue past the end of the nonzero coefficients. -/
theorem maxima_iff (n j : ℕ) :
    (∀ i, c n i ≤ c n j) ↔
      j = peak n ∨ (j = peak n+1 ∧ c n (peak n) = c n (peak n+1)) := by
  constructor
  · intro h
    have hj : j ≤ z n := by
      by_contra! hj
      exact (c_positive (peak_le n)).ne' (le_antisymm
        ((h _).trans (c_vanish hj).le) (peak_pos n).le)
    have lo : peak n ≤ j := le_of_not_gt fun ht =>
      (increasing_to_peak ht (le_refl _)).not_ge (h _)
    have up : j ≤ peak n+1 := by
      by_contra! hup
      have step := after_peak (Nat.lt_succ_self (peak n)) (by omega)
      exact step.not_ge ((h _).trans
        (decreasing_from_peak (by omega : peak n ≤ peak n+1+1) (by omega : peak n+1+1 ≤ j)))
    rcases show j = peak n ∨ j = peak n+1 by omega with he|he
    · exact Or.inl he
    · subst j
      exact Or.inr ⟨rfl, le_antisymm (h _) (peak_drop n)⟩
  · rintro (rfl | ⟨rfl, he⟩) i
    · exact peak_max n i
    · exact (peak_max n i).trans he.le

theorem tie_peaks {n j : ℕ} (hp : 0 < c n j) (he : c n j = c n (j+1)) :
    peak n = j ∧ ∀ i, c n i ≤ c n (j+1) := by
  have hj : j ≤ z n := le_of_not_gt fun h => hp.ne' (c_vanish h)
  have e : peak n = j := by
    apply le_antisymm (Nat.find_min' (has_drop n) he.ge)
    exact le_of_not_gt fun h => (after_peak h hj).ne he.symm
  exact ⟨e, fun i => (peak_max n i).trans ((congrArg (c n) e).trans he).le⟩

end Tags
end SequenceProofs
