module

public import SequenceProofs.TaggedAux
public import SequenceProofs.Boundary

/-!
# Reversing a fixed-width binary suffix and exchanging its bits

The width is part of the data. In particular the suffix 00 becomes 11.
The integer n may have higher bits, which are ignored.
-/

@[expose] public section

namespace SequenceProofs
namespace Mirror

open Tags

/-- Reverse and complement the last w bits. -/
def dualBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, n => 2 * dualBits w n + (1 - n / 2^w % 2)

theorem dual_succ (w n : ℕ) :
    dualBits (w+1) n = 2 * dualBits w n + (1 - n / 2^w % 2) := rfl

theorem dual_lt (w n : ℕ) : dualBits w n < 2^w := by
  induction w with
  | zero => simp [dualBits]
  | succ w ih => rw [dualBits, pow_succ]; omega

theorem dual_pad (w a n : ℕ) :
    dualBits w (2^w*a+n) = dualBits w n := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    rw [dualBits, dualBits, pow_succ, Nat.mul_assoc, ih, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.mul_add_mod]

theorem dual_low (w n : ℕ) :
    dualBits (w+1) n = 2^w * (1 - n%2) + dualBits w (n/2) := by
  induction w with
  | zero => simp [dualBits]
  | succ w ih =>
    rw [dualBits, ih, dual_succ w (n/2), Nat.div_div_eq_div_mul, ← pow_succ']
    rw [pow_succ]
    ring

theorem dual_zero (w : ℕ) : dualBits w 0 = 2^w - 1 := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [dualBits, Nat.zero_div, Nat.zero_mod, Nat.sub_zero,
      ih, mersenne_succ]

theorem dual_twice {w n : ℕ} (hn : n < 2^w) :
    dualBits w (dualBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [dual_succ w n, dual_low, Nat.mul_add_mod,
      Nat.mul_add_div (by decide : 0 < 2)]
    have hb : n / 2^w < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr
      (by simpa [pow_succ'] using hn)
    have he : (1 - n / 2^w % 2) < 2 := Nat.lt_succ_of_le (Nat.sub_le _ _)
    rw [Nat.mod_eq_of_lt he, Nat.div_eq_of_lt he, add_zero, Nat.mod_eq_of_lt hb,
      Nat.sub_sub_self (show n / 2^w ≤ 1 from Nat.le_of_lt_succ hb)]
    have cut := dual_pad w (n/2^w) (n%2^w)
    rw [Nat.div_add_mod] at cut
    rw [cut, ih (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.div_add_mod]

theorem dual_weight (w n : ℕ) : wt (dualBits w n) ≤ w :=
  (wt_le_size _).trans (Nat.size_le.mpr (dual_lt _ _))

/-- Append the last w bits, with zeros on the left if necessary. -/
theorem travel_append (w x : ℕ) {n : ℕ} (hn : n < 2^w) :
    travel w n (row x) = row (2^w*x+n) := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [travel, this]
  | succ w ih =>
    rw [pow_succ] at hn
    rw [travel, ih (by omega : n/2 < 2^w), ← step_row (2^(w+1)*x+n), pow_succ',
      Nat.mul_assoc, Nat.mul_add_mod, Nat.mul_add_div (by decide : 0 < 2)]

/-- Concatenate x with the reverse complement of the shortest word for y.
As throughout this project the word for 0 is empty. -/
def splice (x y : ℕ) : ℕ := 2^y.size * x + dualBits y.size y

end Mirror
end SequenceProofs
