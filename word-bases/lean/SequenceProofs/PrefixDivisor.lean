module

public import SequenceProofs.TagFactor

/-!
# Exact divisors of a fixed-prefix family of polynomial coefficients

For each fixed nonempty prefix q and suffix width w take the coefficient
of X^(q/2) in the tagged polynomial for every word 2^w*q + t. The gcd
is attained by an explicit suffix, unless the entire family is zero.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Tags

open Mirror

/-- Difference of consecutive integer tail masses.
The following lemma proves that there is no truncation. -/
def cutValue (q w t : ℕ) : ℕ :=
  let n := 2^w*q+t
  mass n (q.size-1) - mass n (q.size-1+1)

theorem cutValue_eq {q w t : ℕ} (hq : 0 < q) (ht : t < 2^w) :
    cutValue q w t = unitFactor q * row (dualBits w t) (wt q-1) := by
  have e := coefficient_suffix hq ht
  rw [c, sub_eq_iff_eq_add] at e
  have he : mass (2^w*q+t) (q.size-1) =
      unitFactor q * row (dualBits w t) (wt q-1) + mass (2^w*q+t) (q.size-1+1) :=
    by exact_mod_cast e
  simp only [cutValue, he, Nat.add_sub_cancel]

theorem cutValue_spec {q w t : ℕ} (hq : 0 < q) (ht : t < 2^w) :
    (cutValue q w t : ℚ) = (b (2^w*q+t) (wt (2^w*q+t))).coeff (q/2) := by
  rw [cutValue_eq hq ht, a329369_a379817_factor hq ht, a379817_eq_row, unitFactor]
  push_cast
  rfl

theorem unit_dvd_cut {q w t : ℕ} (hq : 0 < q) (ht : t < 2^w) :
    unitFactor q ∣ cutValue q w t := by
  rw [cutValue_eq hq ht]
  exact Nat.dvd_mul_right _ _

theorem short_suffix {q w t : ℕ} (hq : 0 < q) (ht : t < 2^w) (hs : w < wt q-1) :
    cutValue q w t = 0 := by
  rw [cutValue_eq hq ht, row_vanish ((dual_weight w t).trans_lt hs), mul_zero]

/-- The dual of the suffix is an all-ones word of the prescribed weight. -/
def witness (q w : ℕ) : ℕ := dualBits w (2^(wt q-1)-1)

theorem unit_attained {q w : ℕ} (hq : 0 < q) (hw : wt q-1 ≤ w) :
    witness q w < 2^w ∧ cutValue q w (witness q w) = unitFactor q := by
  have hp : 0 < 2^(wt q-1) := Nat.two_pow_pos _
  have hb : 2^(wt q-1) - 1 < 2^w := by
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    omega
  unfold witness
  refine ⟨dual_lt _ _, ?_⟩
  rw [cutValue_eq hq (dual_lt _ _), dual_twice hb, row_mersenne,
    Nat.stirlingSecond_self, mul_one]

/-- Common divisor of the actual integer coefficients, with gcd(0,...,0)=0. -/
theorem cut_gcd {q : ℕ} (hq : 0 < q) (w : ℕ) :
    (range (2^w)).gcd (cutValue q w) =
      if wt q-1 ≤ w then a284005 (q/2) * (wt q).factorial else 0 := by
  split
  · rename_i hw
    obtain ⟨ht, he⟩ := unit_attained hq hw
    apply Nat.dvd_antisymm
    · change (range (2^w)).gcd (cutValue q w) ∣ unitFactor q
      rw [← he]
      exact gcd_dvd (mem_range.mpr ht)
    · exact dvd_gcd fun i hi => unit_dvd_cut hq (mem_range.mp hi)
  · rename_i hw
    apply Nat.dvd_antisymm (dvd_zero _)
    exact dvd_gcd fun i hi => by
      rw [short_suffix hq (mem_range.mp hi) (Nat.lt_of_not_ge hw)]

end Tags
end SequenceProofs
