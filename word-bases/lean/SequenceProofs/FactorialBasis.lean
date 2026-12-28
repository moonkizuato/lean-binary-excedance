module

public import SequenceProofs.Triangle

/-!
# Falling factorials and the last column

Use B_k(z) = (z-1)...(z-k) and L_n = evalWord n. The operators for
appending a digit have bidiagonal matrices in this basis. Their scale
factors are the reason a square of a factorial occurs in A379817.
-/

@[expose] public section

open Finset

namespace SequenceProofs

/-- B_k has roots 1 through k. -/
def basis : ℕ → ℤ → ℤ
  | 0, _ => 1
  | k+1, z => (z - (k+1 : ℤ)) * basis k z

@[simp] theorem basis_at_one (k : ℕ) :
    basis k 1 = if k = 0 then 1 else 0 := by
  induction k with
  | zero => simp [basis]
  | succ k ih =>
    cases k <;> simp_all [basis]

theorem basis_shift (k : ℕ) (z : ℤ) : basis (k+1) (z+1) = z * basis k z := by
  induction k with
  | zero => simp [basis]
  | succ k ih =>
    rw [basis, ih, basis]
    push_cast
    ring

theorem basis_X (k : ℕ) :
    (fun z => z * basis k z) =
      (fun z => basis (k+1) z + (k+1 : ℤ) * basis k z) := by
  funext z
  rw [basis]
  ring

theorem basis_D (k : ℕ) :
    (fun z => (z+1) * basis (k+1) (z+1) - z * basis (k+1) z) =
      (fun z => (k+2 : ℤ) * basis (k+1) z + ((k+1 : ℤ)*(k+2)) * basis k z) := by
  funext z
  rw [basis_shift, basis]
  ring

/-- The normalized evaluations satisfy exactly the two digit rules for row. -/
theorem evalWord_basis (n k : ℕ) :
    evalWord n (basis k) =
      (k.factorial : ℤ) * (k+1).factorial * row n k := by
  induction n using Nat.binaryRec generalizing k with
  | zero =>
    rw [evalWord_zero, basis_at_one, row_zero]
    cases k <;> simp
  | bit b n ih =>
    cases b with
    | false =>
      simp only [Nat.bit_false]
      rw [evalWord_even, basis_X, evalWord_add, evalWord_mul, ih, ih,
        row_even, Nat.factorial_succ (k+1), Nat.factorial_succ k]
      push_cast
      ring
    | true =>
      simp only [Nat.bit_true]
      cases k with
      | zero =>
        rw [evalWord_odd, row_odd_zero, ← ih]
        congr 1
        funext z
        simp [basis]
      | succ k =>
        rw [evalWord_odd, basis_D, evalWord_add, evalWord_mul, evalWord_mul,
          ih, ih, row_odd_succ, Nat.factorial_succ (k+1), Nat.factorial_succ k]
        push_cast
        ring

/-- Identification of the first column with the permutation count. -/
theorem row_first (n : ℕ) : row n 0 = a329369 n := by
  have h := evalWord_basis n 0
  rw [show basis 0 = (fun _ => 1) by rfl, evalWord_one] at h
  simpa using h.symm

/-- A329369, Formula Conjecture 9, January 27, 2025. -/
theorem a329369_aux (n : ℕ) : a329369 n = aux n (wt n) := by
  simp [aux, row_first]

end SequenceProofs
