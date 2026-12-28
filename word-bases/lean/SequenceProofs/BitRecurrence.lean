module

public import SequenceProofs.Correction

/-!
# A373183, Formulas 1 and 2

The rightmost one controls the three-term identity. The corrected
second formula is the unit-parameter case of the padding identity.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace RowPoly

open Polynomial

/-- A007814 on positive inputs. -/
def valuation (n : ℕ) : ℕ := n.factorization 2

/-- A025480, defined by the binary recursion in its entry. -/
def a025480 : ℕ → ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) 0 (fun b n h => if b then h else n)

theorem a025480_even (n : ℕ) : a025480 (2*n) = n := by
  rw [show 2*n = Nat.bit false n from rfl, a025480, Nat.binaryRec_eq false n (.inl rfl)]
  rfl

theorem a025480_odd (n : ℕ) : a025480 (2*n+1) = a025480 n := by
  rw [show 2*n+1 = Nat.bit true n from rfl, a025480, Nat.binaryRec_eq true n (.inr (fun _ => rfl))]
  rfl

theorem val_odd (n : ℕ) : valuation (2*n+1) = 0 := trailing_even n

theorem val_even {n : ℕ} (hn : n ≠ 0) :
    valuation (2*n) = valuation n + 1 := by
  rw [valuation, valuation, Nat.factorization_mul (by decide : 2 ≠ 0) hn,
      Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two, add_comm]

theorem odd_core {n : ℕ} (hn : 0 < n) :
    n = 2^valuation n * (2*a025480 (n-1)+1) := by
  induction n using Nat.binaryRec' with
  | zero => omega
  | bit b n hb ih =>
    cases b with
    | true =>
      rw [Nat.bit_true, val_odd, Nat.add_sub_cancel, a025480_even, pow_zero, one_mul]
    | false =>
      have h : n ≠ 0 := by intro h; cases hb h
      rw [Nat.bit_false, val_even h, show 2*n-1 = 2*(n-1)+1 by omega, a025480_odd,
        pow_succ', mul_assoc, ← ih (Nat.pos_of_ne_zero h)]

theorem delta_commute (p : ℤ[X]) :
    delta (X*p) = X*p + delta p + X*delta p := by
  simp only [delta, mul_comp, X_comp]
  ring

theorem delta_add (p q : ℤ[X]) : delta (p+q) = delta p + delta q := by
  simp only [delta, add_comp]
  ring

/-- The least significant one gives the polynomial three-term recurrence. -/
theorem a373183_conjecture1 {n : ℕ} (hn : 0 < n) :
    R (2*n) = R n + R (n-2^valuation n) + R (2*n-2^valuation n) := by
  induction n using Nat.binaryRec' with
  | zero => omega
  | bit b n hb ih =>
    cases b with
    | true =>
      rw [Nat.bit_true, val_odd, pow_zero, Nat.add_sub_cancel,
        show 2*(2*n+1)-1 = 2*(2*n)+1 by omega, R_even, R_odd, R_odd, R_even, delta_commute]
    | false =>
      have h : n ≠ 0 := by intro h; cases hb h
      rw [Nat.bit_false, val_even h, pow_succ', ← Nat.mul_sub, ← Nat.mul_sub,
        R_even, ih (Nat.pos_of_ne_zero h), delta_add, delta_add, R_even, R_even,
        ← R_even n, ih (Nat.pos_of_ne_zero h)]

/-- The literal T-sum. -/
noncomputable def rowSum (n m q : ℕ) : ℤ :=
  ∑ i ∈ Icc (trailing n + 1) (wt n + 1),
    T n i * a329369 (2^m*(2^(i-1)-1)+q)

theorem rowSum_eq (n m q : ℕ) : rowSum n m q = lhs5 n 1 m q := by
  refine sum_congr rfl ?_
  intro i hi
  rw [T_reversed n i (lt_of_lt_of_le (Nat.succ_pos _) (mem_Icc.mp hi).1)]

/-- The range corrected in Lecras (2026) is essential. -/
theorem a373183_conjecture2 (n : ℕ) {m q : ℕ} (hq : q < 2^m) :
    (a329369 (2^m*n + q) : ℤ) = rowSum n m q := by
  rw [rowSum_eq, a373183_unit_parameter n hq]
  simp [rhs5, a357990_first_column]

/-- The unrestricted range still printed in A329369 (6) fails. -/
theorem a329369_formula6_counterexample :
    (a329369 (2^0*2+1) : ℤ) ≠ rowSum 2 0 1 := by
  rw [rowSum_eq, ne_comm]
  simpa [rhs5, a357990_first_column] using carry_counterexamples (by decide : 0 < 1)

end RowPoly
end SequenceProofs
