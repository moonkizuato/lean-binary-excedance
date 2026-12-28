module

public import SequenceProofs.Suffix
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# The row polynomials in A373183

A one bit multiplies by X. A zero bit applies X times the forward
difference. On monomials the latter operator has a particularly simple
coefficient kernel. All coefficients are computed in ℤ[X].
-/

@[expose] public section

open Finset

namespace SequenceProofs

namespace RowPoly

open Polynomial

/-- The operator used for appending a zero. -/
noncomputable def delta (p : ℤ[X]) : ℤ[X] := X * (p.comp (X+1) - p)

/-- The coefficient of X^q in delta(X^r). -/
def kernel (r : ℕ) : ℕ → ℤ
  | 0 => 0
  | q+1 => if q < r then (r.choose q : ℤ) else 0

@[simp] theorem kernel_right_zero (r : ℕ) : kernel r 0 = 0 := rfl

@[simp] theorem kernel_left_zero (q : ℕ) : kernel 0 q = 0 := by
  cases q <;> simp [kernel]

theorem kernel_above {r q : ℕ} (h : r < q) : kernel r q = 0 := by
  cases q with
  | zero => omega
  | succ q => rw [kernel, ite_eq_right (by omega : ¬q < r)]

theorem delta_monomial (r q : ℕ) : (delta (X^r)).coeff q = kernel r q := by
  cases q with
  | zero => simp [delta]
  | succ q =>
    rw [delta, coeff_X_mul, coeff_sub, pow_comp, X_comp, coeff_X_add_one_pow,
        coeff_X_pow, kernel]
    rcases lt_trichotomy q r with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.not_gt, h.ne', Nat.choose_eq_zero_of_lt h]

/-- The term on the diagonal is the correction to Pascal's rule. -/
theorem kernel_step (r q : ℕ) :
    kernel (r+1) (q+1) = kernel r (q+1) + kernel r q + if q = r then 1 else 0 := by
  cases q with
  | zero =>
    cases r <;> simp [kernel]
  | succ q =>
    rcases lt_trichotomy (q+1) r with h | h | h
    · simp [kernel, h, h.ne, show q < r by omega,
        Nat.choose_succ_succ, add_comm]
    · subst r
      simp [kernel]
    · simp [kernel, h.ne', show ¬q < r by omega, show ¬q+1 < r by omega]

/-- Read the coefficients of delta(X^m p) from the unshifted polynomial. -/
theorem delta_sum (p : ℤ[X]) {d : ℕ} (hd : p.natDegree ≤ d) (m q : ℕ) :
    (delta (X^m * p)).coeff q =
      ∑ j ∈ range (d+1), p.coeff j * kernel (m+j) q := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
  simp only [delta, mul_sum, Polynomial.sum_comp, ← sum_sub_distrib, finsetSum_coeff]
  refine sum_congr rfl ?_
  intro j _
  rw [show (X:ℤ[X])^m * (C (p.coeff j) * X^j) = C (p.coeff j) * X^(m+j) by
    rw [pow_add]; ring]
  rw [mul_comp, C_comp, ← mul_sub, mul_left_comm, coeff_C_mul, ← delta_monomial]
  rfl

theorem delta_degree (p : ℤ[X]) : (delta p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro q hq
  have h := delta_sum p (le_refl _) 0 q
  rw [pow_zero, one_mul] at h
  rw [h]
  refine sum_eq_zero ?_
  intro j hj
  have := mem_range.mp hj
  rw [kernel_above (by omega : 0+j < q), mul_zero]

/-- The defining polynomials of A373183. -/
noncomputable def R : ℕ → ℤ[X] :=
  Nat.binaryRec (motive := fun _ => ℤ[X]) X
    (fun b _ p => if b then X * p else delta p)

@[simp] theorem R_zero : R 0 = X := Nat.binaryRec_zero _ _

theorem R_even (n : ℕ) : R (2*n) = delta (R n) := by
  have he : delta X = X := by simp [delta]
  rw [show 2*n = Nat.bit false n from rfl, R, Nat.binaryRec_eq false n (.inl he)]
  rfl

theorem R_odd (n : ℕ) : R (2*n+1) = X * R n := by
  rw [show 2*n+1 = Nat.bit true n from rfl, R, Nat.binaryRec_eq true n (.inr (fun _ => rfl))]
  rfl

theorem R_degree (n : ℕ) : (R n).natDegree ≤ wt n + 1 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b with
    | false =>
      simp only [Nat.bit_false, wt_even, R_even]
      exact (delta_degree _).trans ih
    | true =>
      simp only [Nat.bit_true, wt_odd, R_odd]
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      omega

theorem R_const (n : ℕ) : (R n).coeff 0 = 0 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n _ =>
    cases b <;> simp only [Nat.bit_true, Nat.bit_false, R_even, R_odd, delta, coeff_X_mul_zero]

/-- Columns start at 1. Column 0 and entries beyond the right edge vanish. -/
noncomputable def T (n q : ℕ) : ℤ := (R n).coeff q

theorem R_trailing_ones (n m : ℕ) :
    R (2^m * (n+1) - 1) = X^m * R n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 0 < 2^m * (n+1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    have he : 2^(m+1) * (n+1) - 1 = 2*(2^m * (n+1) - 1)+1 := by
      rw [pow_succ', mul_assoc]
      omega
    rw [he, R_odd, ih, pow_succ', mul_assoc]

theorem R_target (k m : ℕ) :
    R (2^(m+1)*(2*k+1)-2) = delta (X^m * R (2*k)) := by
  rw [← R_trailing_ones, ← R_even, pow_succ', mul_assoc, Nat.mul_sub]

end RowPoly
end SequenceProofs
