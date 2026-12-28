module

public import SequenceProofs.A380971Rows
public import SequenceProofs.RowPolynomial

/-!
# Check the natural-language definitions against the printed polynomials

Existence and uniqueness are proved separately for the signed auxiliary
array of A380944 and for the original polynomial recurrence of A380971.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Kurkov

open Polynomial

structure ArrayRules (v : ℕ → ℕ → ℤ) : Prop where
  left : ∀ n, v n 0 = 1
  start : ∀ k, v 0 (k+1) = 0
  odd : ∀ n k, v (2*n+1) (k+1) = v n (k+1) + v n k
  even : ∀ n k, 0 < n →
    v (2*n) (k+1) = ((wt n : ℤ) - (k+1) + 1)*v (2*n+1) (k+1)

theorem array_model : ArrayRules B := by
  refine ⟨B_first, fun k => by simp, B_odd, ?_⟩
  intro n k _
  rw [B_even]
  ring

theorem array_eq {v : ℕ → ℕ → ℤ} (h : ArrayRules v) : v = B := by
  funext n k
  induction n using Nat.binaryRec' generalizing k with
  | zero =>
    cases k with
    | zero => rw [h.left, B_first]
    | succ k => rw [h.start, array_model.start]
  | bit bit n hb ih =>
    cases k with
    | zero => rw [h.left, B_first]
    | succ k =>
      cases bit with
      | false =>
        have hp : 0 < n := Nat.pos_of_ne_zero (by intro hz; cases hb hz)
        rw [Nat.bit_false, h.even n k hp, array_model.even n k hp, h.odd, B_odd, ih, ih]
      | true => rw [Nat.bit_true, h.odd, B_odd, ih, ih]

structure PolynomialRules (P : ℕ → ℤ[X]) : Prop where
  start : P 0 = 0
  odd : ∀ n, P (2*n+1) = X * P n
  even : ∀ n, 0 < n → P (2*n) =
    C (wt n : ℤ) * X * ((X+1)^(wt n) - X^(wt n)) +
      ∑ k ∈ Icc 1 (wt n), C ((k:ℤ)*(P n).coeff k) * X^k

noncomputable def polynomial (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Icc 1 (wt n), C (T n k : ℤ) * X^k

private theorem expand_coeff (n j : ℕ) (f : ℕ → ℤ)
    (h0 : f 0 = 0) (habove : ∀ i, wt n < i → f i = 0) :
    (∑ k ∈ Icc 1 (wt n), C (f k) * X^k).coeff j = f j := by
  rw [finsetSum_coeff, sum_eq_single j]
  · simp
  · intro i _ h
    rw [coeff_C_mul_X_pow, ite_eq_right h.symm]
  · intro h
    rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    rw [mem_Icc] at h
    by_cases hj : j = 0
    · exact hj.symm ▸ h0
    · exact habove j (by omega)

theorem polynomial_coeff (n j : ℕ) : (polynomial n).coeff j = (T n j:ℤ) := by
  exact expand_coeff n j (fun i => (T n i:ℤ)) (by simp) (by intro i h; simp [T_above h])

private theorem weighted_coeff (n j : ℕ) :
    (∑ k ∈ Icc 1 (wt n), C ((k:ℤ)*(polynomial n).coeff k) * X^k).coeff j =
      (j:ℤ)*T n j := by
  simp only [polynomial_coeff]
  exact expand_coeff n j (fun i => (i:ℤ)*T n i) (by simp) (by intro i h; simp [T_above h])

theorem polynomial_model : PolynomialRules polynomial := by
  constructor
  · simp [polynomial]
  · intro n
    ext k
    cases k with
    | zero => simp [polynomial_coeff]
    | succ k => rw [coeff_X_mul, polynomial_coeff, polynomial_coeff, T_odd]
  · intro n _
    ext k
    have h : C (wt n:ℤ) * X * ((X+1)^(wt n) - X^(wt n)) =
        C (wt n:ℤ) * RowPoly.delta (X^(wt n)) := by
      rw [RowPoly.delta, pow_comp, X_comp, mul_assoc]
    rw [polynomial_coeff, coeff_add, weighted_coeff, h, coeff_C_mul, RowPoly.delta_monomial]
    cases k with
    | zero => simp
    | succ k =>
      rw [T_even, RowPoly.kernel]
      split <;> push_cast <;> ring

theorem polynomial_eq {P : ℕ → ℤ[X]} (h : PolynomialRules P) : P = polynomial := by
  funext n
  induction n using Nat.binaryRec' with
  | zero => rw [h.start, polynomial_model.start]
  | bit bit n hb ih =>
    cases bit with
    | false =>
      have hp : 0 < n := Nat.pos_of_ne_zero (by intro hz; cases hb hz)
      rw [Nat.bit_false, h.even n hp, polynomial_model.even n hp, ih]
    | true => rw [Nat.bit_true, h.odd, polynomial_model.odd, ih]

theorem a380971_definitions :
    (∃! v, ArrayRules v) ∧ (∃! P, PolynomialRules P) :=
  ⟨⟨B, array_model, fun _ hv => array_eq hv⟩,
    ⟨polynomial, polynomial_model, fun _ hp => polynomial_eq hp⟩⟩

end Kurkov
end SequenceProofs
