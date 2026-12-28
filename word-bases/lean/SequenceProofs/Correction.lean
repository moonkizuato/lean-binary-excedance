module

public import SequenceProofs.Concatenation

/-!
# A373183 Formula 5: a corrected theorem and two counterexample families

For a suffix q of width m, the padded input has n.size + m bits.
Every missing leading zero contributes a factor of k, because the starting
rising factorial is an eigenvector for the zero-bit operator. A different
obstruction occurs if q is allowed to carry into the prefix.
-/

@[expose] public section

open Finset

namespace SequenceProofs

namespace RowPoly

open Polynomial

/-- The original right hand side. -/
def rhs5 (n k m q : ℕ) : ℤ := k.factorial * a357990 (2^m*n + q) k

/-- Literal quantifiers from the printed formula. -/
def Formula5 : Prop := ∀ n k m q : ℕ, 0 < k → lhs5 n k m q = rhs5 n k m q

/-- A corrected formula for every fixed-width suffix, even for empty prefixes. -/
theorem a373183_corrected5 (n : ℕ) {k m q : ℕ} (hk : 0 < k) (hq : q < 2^m) :
    lhs5 n k m q = (k : ℤ)^(n.size + m - (2^m*n + q).size) * rhs5 n k m q := by
  rw [lhs5_eval n hk hq, U, ← act_append n.size m n q hq, act_padded (concat_lt n hq),
    eval_mul, eval_C, U_at_one]
  rfl

theorem a373183_positive_prefix {n k m q : ℕ} (hn : 0 < n) (hk : 0 < k) (hq : q < 2^m) :
    lhs5 n k m q = rhs5 n k m q := by
  rw [a373183_corrected5 n hk hq, concat_size hn hq, Nat.sub_self, pow_zero, one_mul]

/-- At k = 1 the padding factor always disappears. -/
theorem a373183_unit_parameter (n : ℕ) {m q : ℕ} (hq : q < 2^m) :
    lhs5 n 1 m q = rhs5 n 1 m q := by
  rw [a373183_corrected5 n (by decide : 0 < 1) hq]
  simp

theorem empty_prefix (k : ℕ) (hk : 0 < k) :
    lhs5 0 k 1 0 = (k : ℤ) * k.factorial ∧ rhs5 0 k 1 0 = k.factorial := by
  rw [a373183_corrected5 0 hk (by decide : 0 < 2^1)]
  simp [rhs5]

/-- Merely imposing q < 2^m still leaves infinitely many failures. -/
theorem empty_prefix_counterexamples {k : ℕ} (hk : 1 < k) :
    lhs5 0 k 1 0 ≠ rhs5 0 k 1 0 := by
  obtain ⟨hl,hr⟩ := empty_prefix k (by omega)
  rw [hl,hr]
  intro he
  have he' : k * k.factorial = k.factorial := by exact_mod_cast he
  have h := Nat.mul_right_cancel (Nat.factorial_pos k)
    (he'.trans (one_mul k.factorial).symm)
  omega

/-- A particularly small numerical witness, obtained by proof rewriting. -/
theorem four_ne_two : lhs5 0 2 1 0 = 4 ∧ rhs5 0 2 1 0 = 2 := by
  obtain ⟨hl,hr⟩ := empty_prefix 2 (by decide)
  rw [hl,hr]
  decide

theorem not_formula5 : ¬ Formula5 := by
  intro h
  exact empty_prefix_counterexamples (by decide : 1 < 2) (h 0 2 1 0 (by decide))

theorem count_power_two (r : ℕ) : (a329369 (2^r) : ℤ) = 2^(r+1)-1 := by
  have hh : low (2^r) = 0 := by simp [low, Nat.log_pow (by decide : 1 < 2)]
  have hg : gap (2^r) = r := by simp [gap, hh, Nat.log_pow (by decide : 1 < 2)]
  rw [← a357990_first_column, a357990_step (Nat.two_pow_pos r).ne', hh, hg]
  simp

theorem carry_eval (n : ℕ) {k : ℕ} (hk : 0 < k) :
    lhs5 n k 0 1 = (U n k).eval 2 - (U n k).eval 1 := by
  rw [← U_reconstruct n k hk, eval_finsetSum, eval_finsetSum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i hi
  have hp := lt_of_lt_of_le (Nat.succ_pos _) (mem_Icc.mp hi).1
  rw [pow_zero, one_mul, Nat.sub_add_cancel (Nat.two_pow_pos _), count_power_two,
    Nat.sub_add_cancel hp, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow,
    eval_X, eval_X, one_pow, mul_sub, mul_one]

theorem rising_at_two (k : ℕ) : (rising k).eval 2 = (k+1).factorial := by
  have h := congrArg (Polynomial.eval (1:ℤ)) (rising_shift k)
  rw [eval_mul, eval_X, one_mul, eval_comp, eval_add, eval_X, eval_one, rising_at_one] at h
  exact h

theorem twice_rising_at_three (k : ℕ) :
    2 * (rising k).eval 3 = (k+2).factorial := by
  have h := congrArg (Polynomial.eval (2:ℤ)) (rising_shift k)
  rw [eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one, rising_at_two] at h
  exact h

theorem carry_prefix_two (k : ℕ) (hk : 0 < k) :
    lhs5 2 k 0 1 = (3 * (k:ℤ) * (k+1) + 1) * k.factorial ∧
    rhs5 2 k 0 1 = k.factorial := by
  constructor
  · rw [carry_eval 2 hk]
    have hu : U 2 k = delta (X * rising k) := by
      rw [show 2 = 2*1 by rfl, U_even (by decide : 1 ≠ 0), show 1 = 2*0+1 by rfl,
        U_odd, U_zero]
    rw [hu, delta]
    simp only [eval_mul, eval_sub, eval_comp, eval_add, eval_X, eval_one,
      show (1:ℤ)+1 = 2 by rfl, show (2:ℤ)+1 = 3 by rfl, rising_at_two, rising_at_one]
    calc
      _ = 3 * (2 * (rising k).eval 3) - 6 * ((k+1).factorial : ℤ) + k.factorial := by ring
      _ = _ := by
        rw [twice_rising_at_three, Nat.factorial_succ (k+1), Nat.factorial_succ k]
        push_cast
        ring
  · have h1 (z : ℤ) : a357990 1 z = 1 := by
      rw [a357990_step (by decide : 1 ≠ 0), show low 1 = 0 by decide,
        show gap 1 = 0 by decide]
      simp
    have h3 : a357990 3 k = 1 := by
      rw [a357990_step (by decide : 3 ≠ 0), show low 3 = 1 by decide,
        show gap 3 = 0 by decide, h1, h1]
      simp
    unfold rhs5
    change (k.factorial : ℤ) * a357990 3 k = _
    rw [h3, mul_one]

/-- A nonempty prefix alone does not suffice either. Here q = 2^m. -/
theorem carry_counterexamples {k : ℕ} (hk : 0 < k) :
    lhs5 2 k 0 1 ≠ rhs5 2 k 0 1 := by
  obtain ⟨hl,hr⟩ := carry_prefix_two k hk
  rw [hl,hr]
  intro he
  have he' : (3*k*(k+1)+1)*k.factorial = k.factorial := by exact_mod_cast he
  have h := Nat.mul_right_cancel (Nat.factorial_pos k)
    (he'.trans (one_mul k.factorial).symm)
  have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) hk) (Nat.succ_pos k)
  exact (Nat.ne_of_gt (Nat.succ_lt_succ this)) h

end RowPoly
end SequenceProofs
