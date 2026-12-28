module

public import SequenceProofs.BitRecurrence
public import SequenceProofs.Edges

/-!
# A358612 from a division-free array

A binary digit either multiplies column i by i, or adds the previous
column to that product. Read the odd-indexed rows of this array to
recover the extended Stirling numbers of the second kind.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace RisingRows

open RowPoly

/-- Unsigned coefficients, with the first column numbered one. -/
def B : ℕ → ℕ → ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ → ℕ) (fun i => if i = 1 then 1 else 0)
    (fun b _ v i => i * v i + if b then v (i-1) else 0)

@[simp] theorem B_zero (i : ℕ) : B 0 i = if i = 1 then 1 else 0 := by
  rw [B, Nat.binaryRec_zero]

theorem B_even (n i : ℕ) : B (2*n) i = i * B n i := by
  have he : (fun j : ℕ => j * (if j = 1 then 1 else 0) + if false = true then
      (if j-1 = 1 then 1 else 0) else 0) = fun j => if j = 1 then 1 else 0 := by
    funext j
    by_cases h : j = 1 <;> simp [h]
  rw [show 2*n = Nat.bit false n from rfl, B, Nat.binaryRec_eq false n (.inl he)]
  simp

theorem B_odd (n i : ℕ) : B (2*n+1) i = i * B n i + B n (i-1) := by
  rw [show 2*n+1 = Nat.bit true n from rfl, B,
    Nat.binaryRec_eq true n (.inr (fun _ => rfl))]
  rfl

@[simp] theorem B_empty (n : ℕ) : B n 0 = 0 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih => cases b <;> simp [B_even, B_odd, ih]

@[simp] theorem B_one (n : ℕ) : B n 1 = 1 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih => cases b <;> simp [B_even, B_odd, ih]

theorem B_above {n i : ℕ} (h : wt n + 1 < i) : B n i = 0 := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp only [wt_zero] at h; simp [show i ≠ 1 by omega]
  | bit b n ih =>
    cases b with
    | false =>
      simp only [Nat.bit_false, wt_even] at h ⊢
      rw [B_even, ih h, mul_zero]
    | true =>
      simp only [Nat.bit_true, wt_odd] at h ⊢
      rw [B_odd, ih (by omega : wt n+1 < i), ih (by omega : wt n+1 < i-1)]
      simp

theorem B_edge (n : ℕ) : B n (wt n+1) = row n (wt n) := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false, wt_even, B_even, row_even, row_vanish (Nat.lt_succ_self _), ih]
      simp
    | true =>
      rw [Nat.bit_true, wt_odd, B_odd, B_above (Nat.lt_succ_self _), Nat.add_sub_cancel,
        row_odd_succ, row_vanish (Nat.lt_succ_self _), ih]
      simp

theorem B_shift (n m i : ℕ) : B (2^m*n) i = i^m * B n i := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, B_even, ih, pow_succ', mul_assoc]

/-- A358612 with zero padding outside the triangle. -/
def a358612 (n i : ℕ) : ℕ := B (2*n+1) i

theorem expand (n k : ℕ) :
    a358612 n (k+1) = (k+1) * B n (k+1) + B n k := by
  rw [a358612, B_odd, Nat.add_sub_cancel]

@[simp] theorem col_zero (n : ℕ) : a358612 n 0 = 0 := B_empty _
@[simp] theorem col_one (n : ℕ) : a358612 n 1 = 1 := B_one _

theorem start (k : ℕ) : a358612 0 (k+1) = if k ≤ 1 then 1 else 0 := by
  rw [expand, B_zero, B_zero]
  rcases k with _|_|k
  · rfl
  · rfl
  · simp

theorem odd (n k : ℕ) :
    a358612 (2*n+1) (k+1) = (k+1) * a358612 n (k+1) + a358612 n k :=
  expand (2*n+1) k

theorem even_balance (n k : ℕ) :
    a358612 (2*n) (k+1) + B n k = (k+1) * a358612 n (k+1) := by
  rw [expand, B_even, B_even, expand]
  ring

/-- A certificate of divisibility for the quotient in the even rule. -/
theorem numerator (n k : ℕ) :
    a358612 (2*n) k + a358612 n k = k * (a358612 n k + B n k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [expand, B_even, B_even, expand]
    ring

theorem even (n k : ℕ) (hk : 0 < k) :
    a358612 (2*n) (k+1) = (k+1)*a358612 n (k+1) + a358612 n k -
      (a358612 (2*n) k + a358612 n k) / k := by
  rw [numerator, Nat.mul_div_cancel_left _ hk, ← even_balance]
  omega

/-- The last entry conjectured in A358612. -/
theorem a358612_edge (n : ℕ) : a358612 n (wt n+2) = a341392 n := by
  rw [expand, B_above (Nat.lt_succ_self _), B_edge, row_last_eq, mul_zero, zero_add]

/-- The recurrence from June 2024. Here i = k+1 and g is the valuation. -/
theorem a358612_trailing {n : ℕ} (hn : 0 < n) (k : ℕ) :
    a358612 n (k+1) =
      k^valuation n * a358612 (a025480 (n-1)) k +
      (k+1)^(valuation n+1) * a358612 (a025480 (n-1)) (k+1) := by
  conv_lhs => rw [expand, odd_core hn, B_shift, B_shift]
  rw [pow_succ', mul_assoc, add_comm]
  rfl

theorem B_ones (s k : ℕ) : B (2^s-1) k = Nat.stirlingSecond (s+1) k := by
  induction s generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp [Nat.stirlingSecond_one_right]
      | succ k => rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]; simp
  | succ s ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [mersenne_succ, B_odd, Nat.add_sub_cancel, ih, ih, Nat.stirlingSecond_succ_succ (s+1) k]

theorem a358612_ones (s k : ℕ) : a358612 (2^s-1) k = Nat.stirlingSecond (s+2) k := by
  rw [a358612, ← mersenne_succ, B_ones]

/-- Exact integer presentation of the source. Multiplication by k
clears the denominator, with k strictly positive in the even rule. -/
structure StirlingRules (t : ℕ → ℕ → ℤ) : Prop where
  zero : ∀ n, t n 0 = 0
  one : ∀ n, t n 1 = 1
  init : ∀ k, t 0 (k+1) = if k ≤ 1 then 1 else 0
  odd : ∀ n k, 0 < k → t (2*n+1) (k+1) = ((k:ℤ)+1)*t n (k+1) + t n k
  even : ∀ n k, 0 < n → 0 < k →
    k*t (2*n) (k+1) + (t (2*n) k + t n k) =
      (k:ℤ)*((k+1 : ℤ)*t n (k+1) + t n k)

theorem a358612_rules : StirlingRules (fun n k => (a358612 n k : ℤ)) := by
  constructor
  · simp
  · simp
  · intro k
    simp [start, apply_ite (Nat.cast : ℕ → ℤ)]
  · intro n k _
    rw [odd]
    push_cast
    rfl
  · intro n k _ _
    have h : k*a358612 (2*n) (k+1) + (a358612 (2*n) k + a358612 n k) =
        k*((k+1)*a358612 n (k+1) + a358612 n k) := by
      rw [numerator, ← even_balance]
      ring
    exact_mod_cast h

theorem a358612_unique {t : ℕ → ℕ → ℤ} (ht : StirlingRules t) (n k : ℕ) :
    t n k = (a358612 n k : ℤ) := by
  have hw := a358612_rules
  induction n using Nat.binaryRec' generalizing k with
  | zero =>
    cases k with
    | zero => simp [ht.zero]
    | succ k => exact (ht.init k).trans (hw.init k).symm
  | bit b n hb ih =>
    cases b with
    | false =>
      have hn : 0 < n := Nat.pos_of_ne_zero (by intro e; cases hb e)
      rw [Nat.bit_false]
      induction k with
      | zero => simp [ht.zero]
      | succ k hk =>
        by_cases hz : k = 0
        · simp [hz, ht.one]
        have hp := Nat.pos_of_ne_zero hz
        have ha := ht.even n k hn hp
        rw [hk, ih, ih] at ha
        apply mul_left_cancel₀ (by omega : (k:ℤ) ≠ 0)
        exact add_right_cancel (ha.trans (hw.even n k hn hp).symm)
    | true =>
      rw [Nat.bit_true]
      cases k with
      | zero => simp [ht.zero]
      | succ k =>
        by_cases hz : k = 0
        · simp [hz, ht.one]
        have hp := Nat.pos_of_ne_zero hz
        rw [ht.odd n k hp, ih, ih]
        exact (hw.odd n k hp).symm

end RisingRows
end SequenceProofs
