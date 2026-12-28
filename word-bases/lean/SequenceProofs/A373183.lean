module

public import SequenceProofs.RowPolynomial

/-!
# A373183, Conjecture 9 of June 21, 2026

We first solve a forced Pascal recurrence with arbitrary source coefficients.
At the requested depth the solution is the coefficient vector of
delta(X^m R(2k)), and the index of this polynomial is read off its binary word.
-/

@[expose] public section

open Finset

namespace SequenceProofs

namespace RowPoly

open Polynomial

/-- The auxiliary array e. We start with a zero row, which produces
e(1,k,1) = T(2k,wt(k)+1) at the first update. -/
noncomputable def e : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | _+1, _, 0 => 0
  | n+1, k, q+1 =>
    if q ≤ n then
      e n k (q+1) + e n k q +
        if n-q ≤ wt k then T (2*k) (wt k - (n-q) + 1) else 0
    else 0

theorem e_start (k : ℕ) : e 1 k 1 = T (2*k) (wt k+1) := by simp [e]

theorem e_above {n q : ℕ} (k : ℕ) (h : n < q) : e n k q = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    cases q with
    | zero => omega
    | succ q => rw [e, ite_eq_right (by omega : ¬q ≤ n)]

theorem e_step {n q : ℕ} (k : ℕ) (h : q ≤ n) :
    e (n+1) k (q+1) = e n k (q+1) + e n k q +
      if n-q ≤ wt k then T (2*k) (wt k + q - n + 1) else 0 := by
  rw [e, ite_eq_left h, show wt k - (n-q) = wt k + q - n by omega]

/-- Extend the kernel by zero until the source coefficient enters. -/
theorem delayed_step (n q j w : ℕ) :
    kernel (n+1+j-w) (q+1) =
      kernel (n+j-w) (q+1) + kernel (n+j-w) q + if n+j = w+q then 1 else 0 := by
  by_cases h : w ≤ n+j
  · rw [show n+1+j-w = (n+j-w)+1 by omega, kernel_step]
    simp only [show q = n+j-w ↔ n+j = w+q by omega]
  · rw [show n+1+j-w = 0 by omega, show n+j-w = 0 by omega]
    simp [show n+j ≠ w+q by omega]

/-- A weighted superposition of shifted elementary solutions. -/
def flow (a : ℕ → ℤ) (w n q : ℕ) : ℤ :=
  ∑ j ∈ range (w+1), a j * kernel (n+j-w) q

theorem flow_above (a : ℕ → ℤ) (w : ℕ) {n q : ℕ} (h : n < q) :
    flow a w n q = 0 := by
  refine sum_eq_zero ?_
  intro j hj
  have := mem_range.mp hj
  rw [kernel_above (by omega : n+j-w < q), mul_zero]

theorem flow_step (a : ℕ → ℤ) (w : ℕ) {n q : ℕ} (h : q ≤ n) :
    flow a w (n+1) (q+1) = flow a w n (q+1) + flow a w n q +
      if n-q ≤ w then a (w+q-n) else 0 := by
  unfold flow
  simp only [delayed_step, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
  congr 1
  by_cases hq : n-q ≤ w
  · have he (j : ℕ) : n+j = w+q ↔ j = w+q-n := by omega
    simp only [he, sum_ite_eq', ite_eq_left hq, mem_range, ite_eq_left
      (show w+q-n < w+1 by omega)]
  · have he (j : ℕ) : n+j ≠ w+q := by omega
    simp [he, hq]

/-- Closed form including all initial and zero boundary entries. -/
theorem e_closed (n k q : ℕ) :
    e n k q = flow (fun j => T (2*k) (j+1)) (wt k) n q := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => simp [flow, e]
    | succ q => rw [e, flow_above _ _ (Nat.succ_pos q)]
  | succ n ih =>
    cases q with
    | zero => simp [flow, e]
    | succ q =>
      by_cases h : q ≤ n
      · rw [e_step k h, flow_step _ _ h, ih, ih]
      · have hq : n+1 < q+1 := by omega
        rw [e_above k hq, flow_above _ _ hq]

/-- The exact statement for all m, k, q. The requested domain is q > 0,
and column 0 also agrees. -/
theorem a373183_conjecture9 (m k q : ℕ) :
    T (2^(m+1)*(2*k+1)-2) q = e (m + wt k + 1) k q := by
  have hd : (R (2*k)).natDegree ≤ wt k + 1 := by simpa using R_degree (2*k)
  rw [T, R_target, delta_sum _ hd, sum_range_succ', R_const, zero_mul, add_zero, e_closed]
  unfold flow
  refine sum_congr rfl ?_
  intro j _
  rw [show m + wt k + 1 + j - wt k = m + (j+1) by omega]
  rfl

end RowPoly
end SequenceProofs
