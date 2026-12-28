module

public import SequenceProofs.Correction

/-!
# Level triangles and the coefficients L

The two sums in A373183 (3) and A329369 (8) share a three-index
Eulerian recurrence. We build all the levels simultaneously as coefficients
of polynomials. The diagonal is specified explicitly, including the corner.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Blocks

open Polynomial RowPoly

/-- The coefficient of X^(j+1) is L(s,k,j). -/
noncomputable def P : ℕ → ℕ → ℤ[X]
  | 0, 0 => X
  | 0, _+1 => 0
  | s+1, 0 => P s 0
  | s+1, k+1 => C ((k : ℤ)+2) * P s (k+1) + (X + C ((s : ℤ)-k)) * P s k

@[simp] theorem P_first (s : ℕ) : P s 0 = X := by
  induction s with
  | zero => rfl
  | succ s ih => rw [P, ih]

theorem P_above {s k : ℕ} (h : s < k) : P s k = 0 := by
  induction s generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ s ih =>
    cases k with
    | zero => omega
    | succ k => rw [P, ih (by omega : s < k+1), ih (by omega : s < k)]; simp

@[simp] theorem P_last (s : ℕ) : P s s = X^(s+1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [P, P_above (by omega : s < s+1), ih, pow_succ' X (s+1)]
    simp

@[simp] theorem P_const (s k : ℕ) : (P s k).coeff 0 = 0 := by
  induction s generalizing k with
  | zero => cases k <;> simp [P]
  | succ s ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [P, add_mul, coeff_add, coeff_add, coeff_X_mul_zero, coeff_C_mul, coeff_C_mul]
      simp [ih]

theorem P_vanish {s k i : ℕ} (h : k+1 < i) : (P s k).coeff i = 0 := by
  induction s generalizing k i with
  | zero =>
    cases k with
    | zero => rw [P_first, coeff_X]; simp [show 1 ≠ i by omega]
    | succ k => simp [P]
  | succ s ih =>
    cases k with
    | zero => rw [P_first, coeff_X]; simp [show 1 ≠ i by omega]
    | succ k =>
      cases i with
      | zero => omega
      | succ i =>
        rw [P, add_mul, coeff_add, coeff_add, coeff_X_mul, coeff_C_mul, coeff_C_mul,
          ih (by omega : (k+1)+1 < i+1), ih (by omega : k+1 < i), ih (by omega : k+1 < i+1)]
        simp

/-- Level zero is a sentinel for the missing previous level at m = 1. -/
noncomputable def W (n k : ℕ) : ℕ → ℤ
  | 0 => 0
  | m+1 => (P (n+m) (k+m)).coeff (m+1)

@[simp] theorem W_start (m : ℕ) : W 0 0 (m+1) = 1 := by simp [W]

@[simp] theorem W_diagonal (n m : ℕ) : W (n+1) (n+1) (m+1) = 0 := by
  rw [W, P_last, coeff_X_pow]
  simp

theorem W_outside {n k : ℕ} (h : n < k) (m : ℕ) : W n k (m+1) = 0 := by
  rw [W, P_above (by omega : n+m < k+m), coeff_zero]

/-- The simultaneous level recurrence from OEIS. Its boundary terms
are written without taking predecessors of zero in the index type. -/
theorem W_step (n k m : ℕ) :
    W (n+1) k (m+1) = (k + (m : ℤ) + 1) * W n k (m+1) +
      ((n : ℤ)+1-k) * (if k = 0 then 0 else W n (k-1) (m+1)) + W (n+1) k m := by
  cases k with
  | zero =>
    cases m with
    | zero => simp [W]
    | succ m =>
      simp only [W, Nat.zero_add, Nat.succ_add, Nat.add_succ, Nat.cast_zero,
        Nat.cast_succ, ite_true, mul_zero, add_zero]
      rw [P, add_mul, coeff_add, coeff_add, coeff_C_mul, coeff_X_mul, coeff_C_mul,
        P_vanish (by omega : m+1 < m+1+1)]
      ring
  | succ k =>
    cases m with
    | zero =>
      simp only [W, Nat.cast_zero, Nat.cast_succ, Nat.succ_ne_zero, ite_false,
        Nat.succ_sub_one, add_zero]
      rw [P, add_mul, coeff_add, coeff_add, coeff_C_mul, coeff_X_mul, coeff_C_mul, P_const]
      ring
    | succ m =>
      simp only [W, Nat.succ_add, Nat.add_succ, Nat.cast_succ, Nat.succ_ne_zero, ite_false,
        Nat.succ_sub_one]
      rw [P, add_mul, coeff_add, coeff_add, coeff_C_mul, coeff_X_mul, coeff_C_mul]
      push_cast
      ring

/-- A zero right diagonal for every positive row, as in the four
Eulerian triangles referenced by OEIS. The field step only covers k < n. -/
structure LevelRules (w : ℕ → ℕ → ℕ → ℤ) : Prop where
  bottom : ∀ n k, w n k 0 = 0
  corner : ∀ m, w 0 0 (m+1) = 1
  edge : ∀ n m, w (n+1) (n+1) (m+1) = 0
  step : ∀ n k m, k ≤ n →
    w (n+1) k (m+1) = (k + (m : ℤ) + 1) * w n k (m+1) +
      ((n : ℤ)+1-k) * (if k = 0 then 0 else w n (k-1) (m+1)) + w (n+1) k m

theorem W_rules : LevelRules W :=
  ⟨fun _ _ => rfl, W_start, W_diagonal, fun n k m _ => W_step n k m⟩

theorem W_unique {w : ℕ → ℕ → ℕ → ℤ} (hw : LevelRules w) (n k m : ℕ)
    (hk : k ≤ n) : w n k m = W n k m := by
  cases m with
  | zero => rw [hw.bottom]; rfl
  | succ m =>
    cases n with
    | zero =>
      have h : k = 0 := by omega
      rw [h, hw.corner, W_start]
    | succ n =>
      by_cases h : k = n+1
      · rw [h, hw.edge, W_diagonal]
      rw [hw.step n k m (by omega), W_step, W_unique hw n k (m+1) (by omega),
        W_unique hw n (k-1) (m+1) (by omega), W_unique hw (n+1) k m hk]
termination_by n + m

/-- Extending the definition to k = s gives the missing endpoint in
A329369 (8), with only L(s,s,s) equal to one. -/
noncomputable def L (s k q : ℕ) : ℤ := W (s-q) (k-q) (q+1)

theorem L_coeff {s k q : ℕ} (hk : k ≤ s) (hq : q ≤ k) :
    L s k q = (P s k).coeff (q+1) := by
  rw [L, W, Nat.sub_add_cancel (hq.trans hk), Nat.sub_add_cancel hq]

theorem L_last {s q : ℕ} (hq : q ≤ s) :
    L s s q = if q = s then 1 else 0 := by
  rw [L_coeff (le_refl s) hq, P_last, coeff_X_pow]
  simp [eq_comm]

theorem P_sum {s k : ℕ} (hk : k ≤ s) :
    P s k = ∑ q ∈ range (k+1), C (L s k q) * X^(q+1) := by
  have hd : (P s k).natDegree ≤ k+1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun _ h => P_vanish h
  conv_lhs => rw [(P s k).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
  rw [sum_range_succ', P_const, map_zero, zero_mul, add_zero]
  refine sum_congr rfl ?_
  intro q hq
  rw [L_coeff hk (mem_range_succ_iff.mp hq)]

end Blocks
end SequenceProofs
