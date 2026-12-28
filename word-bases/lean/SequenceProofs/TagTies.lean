module

public import SequenceProofs.TagPeaks

/-!
# Adjacent coefficients and explicit two-peak families

The bit following the cut determines which comparison to make between
two adjacent entries of the dual row. The letters q, w, t denote a
positive prefix, the remaining width, and a suffix fitting that width.
-/

@[expose] public section

namespace SequenceProofs
namespace Tags

open Mirror RowPoly

private theorem next_cut_zero {q w t : ℕ} (hq : 0 < q) (ht : t < 2^w) :
    c (2^(w+1)*q+t) q.size =
      (unitFactor (2*q) : ℚ) * row (dualBits w t) (wt q-1) := by
  have hs : (2*q).size = q.size+1 := by
    simpa using concat_size hq (by decide : 0 < 2^1)
  have hh := coefficient_suffix (by omega : 0 < 2*q) ht
  rw [hs, Nat.add_sub_cancel, wt_even, ← mul_assoc, ← pow_succ] at hh
  exact hh

private theorem next_cut_one {q w t : ℕ} (hq : 0 < q) (ht : t < 2^w) :
    c (2^(w+1)*q+(2^w+t)) q.size =
      (unitFactor (2*q+1) : ℚ) * row (dualBits w t) (wt q) := by
  have hs : (2*q+1).size = q.size+1 := by
    simpa using concat_size hq (by decide : 1 < 2^1)
  have hh := coefficient_suffix (Nat.succ_pos (2*q)) ht
  rw [hs, Nat.add_sub_cancel, wt_odd, Nat.add_sub_cancel,
    show 2^w*(2*q+1)+t = 2^(w+1)*q+(2^w+t) by ring] at hh
  exact hh

private theorem unit_even (q : ℕ) :
    unitFactor (2*q) = (wt q + 1) * unitFactor q := by
  rw [unitFactor, unitFactor, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    wt_even, a284005_step q]
  ring

private theorem unit_odd (q : ℕ) :
    unitFactor (2*q+1) = (wt q + 1)^2 * unitFactor q := by
  rw [unitFactor, unitFactor, show (2*q+1)/2 = q by omega, wt_odd, Nat.factorial_succ,
    a284005_step q]
  ring

/-- In the zero case, for a prefix with j+2 ones the sign of the
difference is exactly the sign of the adjacent row difference. -/
theorem increment_zero {q w t j : ℕ} (hq : 0 < q) (ht : t < 2^w) (hw : wt q = j+2) :
    c (2^(w+1)*q+t) q.size - c (2^(w+1)*q+t) (q.size-1) =
      (unitFactor q : ℚ) * ((row (dualBits w t) (j+1) : ℚ) - row (dualBits w t) j) := by
  have ht' : t < 2^(w+1) := by rw [pow_succ]; omega
  rw [next_cut_zero hq ht, coefficient_suffix hq ht', dual_succ, Nat.div_eq_of_lt ht,
    Nat.zero_mod, Nat.sub_zero, unit_even, hw, show j+2-1 = j+1 by omega, row_odd_succ]
  push_cast
  ring

theorem increment_zero_first {q w t : ℕ} (hq : 0 < q) (ht : t < 2^w) (hw : wt q = 1) :
    c (2^(w+1)*q+t) q.size = 2 * c (2^(w+1)*q+t) (q.size-1) := by
  have ht' : t < 2^(w+1) := by rw [pow_succ]; omega
  rw [next_cut_zero hq ht, coefficient_suffix hq ht', dual_succ, Nat.div_eq_of_lt ht,
    Nat.zero_mod, Nat.sub_zero, unit_even, hw, Nat.sub_self, row_odd_zero]
  push_cast
  ring

theorem increment_one {q w t j : ℕ} (hq : 0 < q) (ht : t < 2^w) (hw : wt q = j+1) :
    c (2^(w+1)*q+(2^w+t)) q.size - c (2^(w+1)*q+(2^w+t)) (q.size-1) =
      (unitFactor q : ℚ) * (((j:ℚ)+2) * row (dualBits w t) (j+1) -
        ((j:ℚ)+1) * row (dualBits w t) j) := by
  have ht' : 2^w+t < 2^(w+1) := by rw [pow_succ]; omega
  have he : dualBits (w+1) (2^w+t) = 2*dualBits w t := by
    rw [dual_succ]
    have hp : dualBits w (2^w+t) = dualBits w t := by simpa using dual_pad w 1 t
    have hd : (2^w+t) / 2^w = 1 := by
      simpa only [mul_one, Nat.div_eq_of_lt ht, add_zero] using
        Nat.mul_add_div (Nat.two_pow_pos w) 1 t
    rw [hp, hd]
    rfl
  rw [next_cut_one hq ht, coefficient_suffix hq ht', he, unit_odd, hw, Nat.add_sub_cancel,
    row_even]
  push_cast
  ring

/-- A positive tie in one row produces an entire family of double maxima
in the tagged polynomials. -/
theorem lift_tie {q w t j : ℕ} (hq : 0 < q) (ht : t < 2^w) (hw : wt q = j+2)
    (he : row (dualBits w t) (j+1) = row (dualBits w t) j)
    (hp : 0 < row (dualBits w t) j) (i : ℕ) :
    (∀ l, c (2^(w+1)*q+t) l ≤ c (2^(w+1)*q+t) i) ↔
      i = q.size-1 ∨ i = q.size := by
  have h1 : q.size-1+1 = q.size := Nat.sub_add_cancel (Nat.size_pos.mpr hq)
  have hd := increment_zero hq ht hw
  rw [he, sub_self, mul_zero, sub_eq_zero] at hd
  have hpos : 0 < c (2^(w+1)*q+t) (q.size-1) := by
    rw [← hd, next_cut_zero hq ht, hw, show j+2-1 = j+1 by omega, he]
    exact mul_pos (Nat.cast_pos.mpr (unit_pos _)) (Nat.cast_pos.mpr hp)
  have e := (tie_peaks hpos (by rw [h1, hd])).1
  rw [maxima_iff, e, h1, and_iff_left hd.symm]

theorem two_ones_peaks {q : ℕ} (hw : wt q = 2) (i : ℕ) :
    (∀ l, c (4*q) l ≤ c (4*q) i) ↔ i = q.size-1 ∨ i = q.size := by
  have hq : 0 < q := by
    by_contra! hh
    rw [show q = 0 by omega, wt_zero] at hw
    omega
  simpa using lift_tie (j:=0) hq (by decide : 0 < 2^1) hw (by decide) (by decide) i

theorem three_ones_peaks {q : ℕ} (hw : wt q = 3) (i : ℕ) :
    (∀ l, c (256*q+70) l ≤ c (256*q+70) i) ↔ i = q.size-1 ∨ i = q.size := by
  have hq : 0 < q := by
    by_contra! hh
    rw [show q = 0 by omega, wt_zero] at hw
    omega
  exact lift_tie (j:=1) hq (by decide : 70 < 2^7) hw (by decide) (by decide) i

end Tags
end SequenceProofs
