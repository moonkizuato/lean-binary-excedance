module

public import SequenceProofs.Suffix
public import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# A triangular array built by appending digits

Start with the row [1]. Each new bit gives a short, division-free update.
A later theorem will recover this array from the linear systems in A379817.
Here we establish the edge values, the Stirling rows, and the connection
to the original recurrence with columns in the opposite order.
-/

@[expose] public section

open Finset

namespace SequenceProofs

def startRow (k : ℕ) : ℕ := if k = 0 then 1 else 0

def addOne (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => v 0
  | k+1 => v k + (k+2) * v (k+1)

def addZero (v : ℕ → ℕ) (k : ℕ) : ℕ := (k+1) * addOne v (k+1)

/-- The right-to-left version of the auxiliary array in A329369. -/
def row : ℕ → ℕ → ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ → ℕ) startRow
    (fun b _ v => if b then addOne v else addZero v)

@[simp] theorem row_zero (k : ℕ) : row 0 k = if k = 0 then 1 else 0 := by
  rw [row, Nat.binaryRec_zero, startRow]

theorem row_even (n k : ℕ) :
    row (2*n) k = (k+1) * (row n k + (k+2) * row n (k+1)) := by
  have h : addZero startRow = startRow := by
    funext j
    cases j <;> simp [addZero, addOne, startRow]
  rw [show 2*n = Nat.bit false n from rfl, row, Nat.binaryRec_eq false n (.inl h)]
  rfl

theorem row_odd_eq (n : ℕ) : row (2*n+1) = addOne (row n) := by
  rw [show 2*n+1 = Nat.bit true n from rfl, row, Nat.binaryRec_eq true n (.inr (fun _ => rfl))]
  rfl

@[simp] theorem row_odd_zero (n : ℕ) : row (2*n+1) 0 = row n 0 := by
  rw [row_odd_eq, addOne]

theorem row_odd_succ (n k : ℕ) :
    row (2*n+1) (k+1) = row n k + (k+2) * row n (k+1) := by
  rw [row_odd_eq, addOne]

theorem row_even_odd (n k : ℕ) : row (2*n) k = (k+1) * row (2*n+1) (k+1) := by
  rw [row_even, row_odd_succ]

theorem row_vanish {n k : ℕ} (h : wt n < k) : row n k = 0 := by
  induction n using Nat.binaryRec generalizing k with
  | zero =>
    rw [wt_zero] at h
    simp [h.ne']
  | bit b n ih =>
    cases b with
    | false =>
      simp only [Nat.bit_false, wt_even] at h ⊢
      rw [row_even, ih h, ih (by omega : wt n < k+1)]
      simp
    | true =>
      simp only [Nat.bit_true, wt_odd] at h ⊢
      cases k with
      | zero => omega
      | succ k =>
        rw [row_odd_succ, ih (by omega : wt n < k), ih (by omega : wt n < k+1)]
        simp

theorem row_last (n : ℕ) :
    row n (wt n) * (wt n + 1).factorial = a284005 n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b with
    | false =>
      simp only [Nat.bit_false, wt_even, row_even, a284005_even]
      rw [row_vanish (Nat.lt_succ_self _), ← ih]
      ring
    | true =>
      simp only [Nat.bit_true, wt_odd, row_odd_succ, a284005_odd]
      rw [row_vanish (Nat.lt_succ_self _), Nat.factorial_succ (wt n+1), ← ih]
      ring

/-- A341392. Division is exact by `row_last`. -/
def a341392 (n : ℕ) : ℕ := a284005 n / (wt n + 1).factorial

theorem row_last_eq (n : ℕ) : row n (wt n) = a341392 n := by
  rw [a341392, ← row_last n, Nat.mul_div_cancel _ (Nat.factorial_pos _)]

theorem mersenne_succ (r : ℕ) : 2^(r+1)-1 = 2*(2^r-1)+1 := by
  have := Nat.two_pow_pos r
  rw [pow_succ]
  omega

@[simp] theorem wt_mersenne (r : ℕ) : wt (2^r-1) = r := by
  induction r with
  | zero => simp
  | succ r ih => rw [mersenne_succ, wt_odd, ih]

/-- The rows at binary words consisting entirely of ones. -/
theorem row_mersenne (r k : ℕ) :
    row (2^r-1) k = Nat.stirlingSecond (r+1) (k+1) := by
  induction r generalizing k with
  | zero =>
    cases k
    · simp [Nat.stirlingSecond_one_right]
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      simp
  | succ r ih =>
    rw [mersenne_succ]
    cases k with
    | zero => rw [row_odd_zero, ih, Nat.stirlingSecond_one_right, Nat.stirlingSecond_one_right]
    | succ k =>
      rw [row_odd_succ, ih, ih, Nat.stirlingSecond_succ_succ (r+1) (k+1)]
      ring

/-- Reverse columns on the finite row, and extend by zero to its right. -/
def aux (n k : ℕ) : ℕ := if k ≤ wt n then row n (wt n - k) else 0

@[simp] theorem aux_base (n : ℕ) : aux n 0 = a341392 n := by
  simp [aux, row_last_eq]

@[simp] theorem aux_zero_succ (k : ℕ) : aux 0 (k+1) = 0 := by simp [aux]

theorem aux_rev {n k : ℕ} (h : k ≤ wt n) : aux n (wt n-k) = row n k := by
  simp [aux, Nat.sub_sub_self h]

/-- The odd rule includes n = 0, fixing aux 1 1 = 1. -/
theorem aux_odd (n k : ℕ) :
    aux (2*n+1) (k+1) = aux n (k+1) + (wt n + 2 - (k+1)) * aux n k := by
  rcases lt_trichotomy k (wt n) with h | h | h
  · have he : wt n - k = (wt n - (k+1)) + 1 := by omega
    simp only [aux, wt_odd, ite_eq_left (by omega : k+1 ≤ wt n+1),
      ite_eq_left (by omega : k+1 ≤ wt n), ite_eq_left h.le]
    rw [show wt n + 1 - (k+1) = wt n - k by omega, he, row_odd_succ]
    rw [show wt n - (k+1) + 2 = wt n + 2 - (k+1) by omega]
  · subst k
    simp [aux]
  · simp [aux, show ¬k + 1 ≤ wt n + 1 by omega, show ¬k + 1 ≤ wt n by omega,
      show ¬k ≤ wt n by omega]

theorem aux_even (n k : ℕ) :
    aux (2*n) (k+1) = (wt n + 1 - (k+1)) * aux (2*n+1) (k+1) := by
  by_cases h : k+1 ≤ wt n
  · simp only [aux, wt_even, wt_odd, ite_eq_left h, ite_eq_left (by omega : k+1 ≤ wt n+1)]
    rw [row_even_odd, show wt n - (k+1) + 1 = wt n + 1 - (k+1) by omega]
  · simp [aux, h, show wt n + 1 - (k+1) = 0 by omega]

end SequenceProofs
