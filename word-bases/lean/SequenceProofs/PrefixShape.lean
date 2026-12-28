module

public import SequenceProofs.TagFactor

/-!
# The two factors in the coefficient recurrence

The prefix product has decreasing consecutive ratios. If the nonzero
coefficients of the shorter word are log-concave, their positive tail
sums are strictly log-concave, including the final drop to zero.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Tags

/-- Log-concavity in order of increasing nonzero exponents.
The zeros following the last coefficient are allowed. -/
def LogConcaveRow (n : ℕ) : Prop :=
  ∀ i, c n i * c n (i+2) ≤ c n (i+1)^2

theorem mass_pos {n k : ℕ} (hk : k ≤ z n) : 0 < (mass n k : ℚ) := by
  have h := c_positive hk
  rw [c] at h
  exact lt_of_le_of_lt (Nat.cast_nonneg _) (sub_pos.mp h)

theorem mass_descends {n k : ℕ} (hk : k ≤ z n) :
    (mass n (k+1) : ℚ) < mass n k :=
  sub_pos.mp (c_positive hk)

theorem tail_step {n : ℕ} (h : LogConcaveRow n) {k : ℕ} (hk : k < z n) :
    c n k * mass n (k+2) < c n (k+1) * mass n (k+1) := by
  by_cases he : k+1 = z n
  · rw [mass_vanish n (k+2) (by omega), Nat.cast_zero, mul_zero]
    exact mul_pos (c_positive hk) (mass_pos hk)
  have next := tail_step h (show k+1 < z n by omega)
  have shift : c n (k+1) * mass n (k+2) < c n (k+2) * mass n (k+1) := by
    apply lt_of_sub_pos
    have hh := sub_pos.mpr next
    convert hh using 1
    unfold c
    ring
  apply lt_of_mul_lt_mul_left _ (c_positive hk).le
  calc
    c n (k+1) * (c n k * mass n (k+2)) =
        c n k * (c n (k+1) * mass n (k+2)) := by ring
    _ < c n k * (c n (k+2) * mass n (k+1)) :=
      mul_lt_mul_of_pos_left shift (c_positive hk.le)
    _ = c n k * c n (k+2) * mass n (k+1) := by ring
    _ ≤ c n (k+1)^2 * mass n (k+1) :=
      mul_le_mul_of_nonneg_right (h k) (Nat.cast_nonneg _)
    _ = _ := by ring
termination_by z n - k
decreasing_by omega

theorem tail_strict {n : ℕ} (h : LogConcaveRow n) {k : ℕ} (hk : k < z n) :
    (mass n k : ℚ) * mass n (k+2) < (mass n (k+1) : ℚ)^2 := by
  apply lt_of_sub_pos
  have hh := sub_pos.mpr (tail_step h hk)
  convert hh using 1
  unfold c
  ring

theorem prefix_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < prefixFactor n i := by
  rw [prefixFactor_eq hn]
  exact mult_pos _ _ _

theorem prefix_step {n : ℕ} (hn : 0 < n) (i : ℕ) :
    prefixFactor n (i+1) =
      prefixFactor n i * (1 + (wt (pref n.size n (i+1)) : ℚ)⁻¹) := by
  simp only [prefixFactor_eq hn, mult, prod_range_succ, one_div]

theorem half_le_weight (x : ℕ) : wt (x/2) ≤ wt x := by
  have h := Nat.div_add_mod x 2
  rcases Nat.mod_two_eq_zero_or_one x with hx|hx
  · rw [hx, add_zero] at h
    exact (wt_even (x/2)).symm.le.trans (congrArg wt h).le
  · rw [hx] at h
    exact (Nat.le_succ _).trans ((wt_odd (x/2)).symm.le.trans (congrArg wt h).le)

theorem prefix_log_concave {n i : ℕ} (hi : i+1 < n.size) :
    prefixFactor n i * prefixFactor n (i+2) ≤ prefixFactor n (i+1)^2 := by
  have hn : 0 < n := Nat.size_pos.mp (by omega)
  have le := half_le_weight (pref n.size n (i+2))
  rw [pref_half hi n] at le
  have pos := wt_pos (prefix_ne_zero (show i < n.size by omega))
  have hr : (wt (pref n.size n (i+2)) : ℚ)⁻¹ ≤ (wt (pref n.size n (i+1)) : ℚ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr le)
  rw [prefix_step hn (i+1)]
  calc
    _ ≤ prefixFactor n i * (prefixFactor n (i+1) *
        (1 + (wt (pref n.size n (i+1)) : ℚ)⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_right hr 1) (prefix_pos hn _).le) (prefix_pos hn _).le
    _ = _ := by rw [prefix_step hn i]; ring

/-- The word begins with a one followed by gap(n) zeros. -/
theorem prefix_single_bit {n i : ℕ} (hn : 0 < n) (hi : i ≤ gap n) :
    wt (pref n.size n (i+1)) = 1 := by
  have hl : (low n).size ≤ Nat.log 2 n := Nat.size_le.mpr (low_lt hn)
  unfold gap at hi
  have hz : pref (Nat.log 2 n) (low n) i = 0 :=
    Nat.div_eq_of_lt (Nat.size_le.mp (by omega : (low n).size ≤ Nat.log 2 n-i))
  have h := pref_top (by omega : i ≤ Nat.log 2 n) (low n)
  rw [hz, show 2^Nat.log 2 n+low n = n from low_decomp hn, ← size_of_pos hn] at h
  rw [h, wt_top (Nat.two_pow_pos _), wt_zero]

theorem initial_doubling {n i : ℕ} (hn : 0 < n) (hi : i < gap n) :
    c n (i+1) = 2 * c n i := by
  rw [c_mass hn (i+1), c_mass hn i, prefix_step hn, prefix_single_bit hn hi.le,
    Nat.sub_eq_zero_of_le hi, Nat.sub_eq_zero_of_le hi.le, Nat.cast_one, inv_one]
  ring

end Tags
end SequenceProofs
