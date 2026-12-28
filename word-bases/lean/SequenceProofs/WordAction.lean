module

public import SequenceProofs.A373183
public import SequenceProofs.Triangle

/-!
# Acting on a polynomial by a word of a specified width

The distinction between a bit string of width m and the shortest binary
representation of its value is essential for A373183, Conjecture 5.
-/

@[expose] public section

open Finset

namespace SequenceProofs

namespace RowPoly

open Polynomial

/-- Read exactly w bits of n, in order from most significant to least. -/
noncomputable def act : ℕ → ℕ → ℤ[X] → ℤ[X]
  | 0, _, p => p
  | w+1, n, p =>
    let t := act w (n/2) p
    if n % 2 = 1 then X * t else delta t

theorem act_even (w n : ℕ) (p : ℤ[X]) :
    act (w+1) (2*n) p = delta (act w n p) := by
  rw [act]
  simp

theorem act_odd (w n : ℕ) (p : ℤ[X]) :
    act (w+1) (2*n+1) p = X * act w n p := by
  rw [act]
  simp [show (2*n+1)/2 = n by omega]

/-- Concatenation of fixed-width binary words composes their actions. -/
theorem act_append (u w n q : ℕ) (hq : q < 2^w) (p : ℤ[X]) :
    act (u+w) (2^w*n+q) p = act w q (act u n p) := by
  induction w generalizing q with
  | zero =>
    have h0 : q = 0 := by simpa using hq
    simp [h0, act]
  | succ w ih =>
    rw [pow_succ] at hq
    rw [Nat.add_succ, act, act]
    simp only [pow_succ' 2 w, mul_assoc, Nat.mul_add_mod, Nat.mul_add_div (by decide : 0 < 2),
      ih (q/2) (by omega)]

theorem act_mul (w n : ℕ) (c : ℤ) (p : ℤ[X]) :
    act w n (C c * p) = C c * act w n p := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [act, act]
    rw [ih]
    split
    · ring
    · simp only [delta, mul_comp, C_comp]
      ring

theorem act_sub (w n : ℕ) (p r : ℤ[X]) :
    act w n (p - r) = act w n p - act w n r := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [act, act, act]
    rw [ih]
    split
    · ring
    · simp only [delta, sub_comp]
      ring

theorem act_sum (w n : ℕ) (s : Finset ℕ) (p : ℕ → ℤ[X]) :
    act w n (∑ i ∈ s, p i) = ∑ i ∈ s, act w n (p i) := by
  induction w generalizing n with
  | zero => simp [act]
  | succ w ih =>
    simp only [act, ih]
    by_cases h : n % 2 = 1
    · simp only [ite_eq_left h, mul_sum]
    · simp only [ite_eq_right h, delta, Polynomial.sum_comp, ← sum_sub_distrib, mul_sum]

/-- Rising factorial x(x+1)...(x+k-1), with empty product 1. -/
noncomputable def rising (k : ℕ) : ℤ[X] :=
  ∏ i ∈ range k, (X + C (i : ℤ))

@[simp] theorem rising_zero : rising 0 = 1 := by simp [rising]

@[simp] theorem rising_one : rising 1 = X := by simp [rising]

theorem rising_succ (k : ℕ) : rising (k+1) = (X + C (k : ℤ)) * rising k := by
  rw [rising, prod_range_succ, mul_comm]
  rfl

theorem rising_shift (k : ℕ) : X * (rising k).comp (X+1) = rising (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ k, mul_comp, add_comp, X_comp, C_comp, mul_left_comm, ih, rising_succ (k+1)]
    simp only [Nat.cast_succ, map_add, map_one]
    ring

theorem delta_rising (k : ℕ) : delta (rising k) = C (k : ℤ) * rising k := by
  rw [delta, mul_sub, rising_shift, rising_succ]
  ring

theorem X_rising (k : ℕ) : X * rising k = rising (k+1) - C (k : ℤ) * rising k := by
  rw [rising_succ]
  ring

theorem act_zeros (w k : ℕ) :
    act w 0 (rising k) = C ((k : ℤ)^w) * rising k := by
  induction w with
  | zero => simp [act]
  | succ w ih =>
    have he := act_even w 0 (rising k)
    rw [mul_zero] at he
    rw [he, ih, delta, mul_comp, C_comp, ← mul_sub, mul_left_comm, ← delta,
      delta_rising, pow_succ, map_mul, mul_assoc]

/-- The generalized row polynomial, without padding the word n. -/
noncomputable def U (n k : ℕ) : ℤ[X] := act n.size n (rising k)

theorem act_padded {n w : ℕ} (h : n < 2^w) (k : ℕ) :
    act w n (rising k) = C ((k : ℤ)^(w-n.size)) * U n k := by
  have ha := act_append (w-n.size) n.size 0 n (Nat.lt_size_self n) (rising k)
  rw [Nat.sub_add_cancel (Nat.size_le.mpr h), mul_zero, zero_add, act_zeros, act_mul] at ha
  exact ha

@[simp] theorem U_zero (k : ℕ) : U 0 k = rising k := by simp [U, act]

theorem U_even {n : ℕ} (hn : n ≠ 0) (k : ℕ) : U (2*n) k = delta (U n k) := by
  have h : (2*n).size = n.size+1 := Nat.size_bit (b := false) (n := n) (by simp [hn])
  rw [U, h, act_even]
  rfl

theorem U_odd (n k : ℕ) : U (2*n+1) k = X * U n k := by
  have h : (2*n+1).size = n.size+1 := Nat.size_bit (b := true) (n := n) (by simp)
  rw [U, h, act_odd]
  rfl

theorem U_one (n : ℕ) : U n 1 = R n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    cases b with
    | false =>
      have hn : n ≠ 0 := by intro hn; cases hb hn
      rw [Nat.bit_false, U_even hn, R_even, ih]
    | true => rw [Nat.bit_true, U_odd, R_odd, ih]

end RowPoly
end SequenceProofs
