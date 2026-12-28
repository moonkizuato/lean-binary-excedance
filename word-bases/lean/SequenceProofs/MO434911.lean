module

public import SequenceProofs.SingleGapFormula

/-!
# MathOverflow 434911 as a statement about arbitrary recurrences

The question gives a and q by recursive identities. This file both
constructs a solution of those rules and quantifies over every solution.
No bound is imposed on the indices in either final theorem.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace MO434911

open RowPoly RisingRows Polynomial

structure Rules (q a : ℕ → ℕ) : Prop where
  odd_q : ∀ n, q (2*n+1) = 0
  even_q : ∀ n, 1 ≤ n → q (2*n) = q n + 1
  zero : a 0 = 1
  odd : ∀ n, a (2*n+1) = a n
  even : ∀ n, 1 ≤ n → a (2*n) = a n + a (n-2^q n) + a (2*n-2^q n)

theorem model : Rules valuation a329369 := by
  refine ⟨val_odd, fun n hn => val_even (by omega), a329369_zero, ?_, ?_⟩
  · intro n
    apply Int.ofNat_inj.mp
    rw [← R_at_one, R_odd, eval_mul, eval_X, one_mul, R_at_one]
  · intro n hn
    apply Int.ofNat_inj.mp
    rw [← R_at_one, a373183_conjecture1 hn, eval_add, eval_add, R_at_one, R_at_one,
      R_at_one, Nat.cast_add, Nat.cast_add]

theorem val_unique {q a : ℕ → ℕ} (h : Rules q a) {n : ℕ} (hn : 0 < n) :
    q n = valuation n := by
  induction n using Nat.binaryRec' with
  | zero => omega
  | bit b n hb ih =>
    cases b with
    | true => rw [Nat.bit_true, h.odd_q, val_odd]
    | false =>
      have hp : n ≠ 0 := by intro he; cases hb he
      rw [Nat.bit_false, h.even_q n (by omega), ih (Nat.pos_of_ne_zero hp), val_even hp]

theorem count_unique {q a : ℕ → ℕ} (h : Rules q a) : a = a329369 := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz, h.zero, a329369_zero]
    let k := n/2
    rcases Nat.mod_two_eq_zero_or_one n with he|he
    · have hnk : n = 2*k := by unfold k; omega
      have hk : 0 < k := by omega
      have hp := Nat.two_pow_pos (valuation k)
      rw [hnk, h.even k hk, model.even k hk, val_unique h hk,
        ih k (by omega), ih (k-2^valuation k) (by omega),
        ih (2*k-2^valuation k) (by omega)]
    · have hnk : n = 2*k+1 := by unfold k; omega
      rw [hnk, h.odd, model.odd, ih k (by omega)]

/-- The original one-missing-bit conjecture in the question, with the
complete coefficient displayed. Zero-extension at negative Stirling
indices is valid since n-p is positive. -/
theorem original (q a : ℕ → ℕ) (h : Rules q a)
    (n m p : ℕ) (hn : 2 < n) (hp : 0 < p) (hl : p < n-1) :
    (a (2^m*(2^n-2^p-1)) : ℚ) =
      ∑ i ∈ Icc 1 n, (i.factorial:ℚ)*(i:ℚ)^m*(-1)^(n-i) *
        (((i:ℚ)-p+1)*Nat.stirlingSecond n i - Nat.stirlingSecond (n-p) (i-p) +
          ∑ j ∈ range (p-1),
            ((p:ℚ)-j-1)*Nat.stirlingSecond (n-p) (i-j) / (j.factorial : ℚ) *
            ∑ k ∈ range (j+1), ((i:ℚ)-k)^p * j.choose k * (-1)^k) := by
  rw [count_unique h]
  exact a329369_conjecture5 n m p hp (by omega)

/-- The simplified integer formula. The range now includes p = 0 and
p = n-1. Natural subtraction in the coefficient is exact by
RisingRows.missing_transition. -/
theorem simplified (q a : ℕ → ℕ) (h : Rules q a) (n m p : ℕ) (hl : p < n) :
    (a (2^m*(2^n-2^p-1)) : ℤ) =
      ∑ i ∈ Icc 1 n, (i.factorial:ℤ)*(i:ℤ)^m*(-1)^(n-i) *
        (↑(Nat.stirlingSecond (n+1) i -
          ∑ j ∈ range (p+1), p.choose j * Nat.stirlingSecond (n-p+j) (i-1)) : ℤ) := by
  rw [count_unique h]
  exact shorter_evaluation n m p hl

end MO434911
end SequenceProofs
