module
public import Mathlib.Algebra.Group.ForwardDiff
public import WordBases.ManyLights

/-! Sign certificates for polynomials on an integer half-line. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Polynomial Finset

/-- The sequence checked at the start of a Newton expansion. -/
def firstDiff (P : Polynomial ℚ) (x : ℚ) (j : ℕ) :=
  (fwdDiff 1)^[j] P.eval x

/-- Every sampled value may be rational. A bound on the degree and
nonnegative forward differences through that degree suffice. -/
theorem newton_guard {P : Polynomial ℚ} {x : ℚ} {d : ℕ}
    (deg : P.natDegree ≤ d) (ok : ∀ j, 1≤j → j≤d → 0 ≤ firstDiff P x j) (n : ℕ) :
    P.eval x ≤ P.eval (x+n) := by
  have e := shift_eq_sum_fwdDiff_iter (1 : ℚ) P.eval n x
  rw [nsmul_eq_mul,mul_one] at e
  rw [e,Finset.sum_range_succ']
  have pos : 0 ≤ ∑ i ∈ range n, n.choose (i+1) • (fwdDiff 1)^[i+1] P.eval x := by
    apply sum_nonneg
    intro i _
    apply smul_nonneg (Nat.zero_le _)
    by_cases le : i+1 ≤ d
    · exact ok (i+1) (Nat.succ_pos _) le
    rw [P.fwdDiff_iter_eq_zero_of_degree_lt (deg.trans_lt (lt_of_not_ge le))]
    exact le_rfl
  simpa using le_add_of_nonneg_left (a:=P.eval x) pos

theorem newton_no_unit {P : Polynomial ℚ} {x : ℚ} {d : ℕ}
    (deg : P.natDegree ≤ d) (start : 1 < P.eval x)
    (ok : ∀ j, 1≤j → j≤d → 0 ≤ firstDiff P x j) (n : ℕ) :
    P.eval (x+n) ≠ 1 ∧ P.eval (x+n) ≠ -1 := by
  have h := start.trans_le (newton_guard deg ok n)
  constructor <;> linarith

theorem newton_constant {P : Polynomial ℚ} {x : ℚ} {d : ℕ}
    (deg : P.natDegree ≤ d) (ok : ∀ j, 1≤j → j≤d → firstDiff P x j=0) (n : ℕ) :
    P.eval (x+n) = P.eval x := by
  have e := shift_eq_sum_fwdDiff_iter (1 : ℚ) P.eval n x
  rw [nsmul_eq_mul,mul_one] at e
  rw [e,Finset.sum_range_succ']
  have z : ∀ i, (fwdDiff 1)^[i+1] P.eval x = 0 := by
    intro i
    by_cases le : i+1 ≤ d
    · exact ok (i+1) (Nat.succ_pos _) le
    rw [P.fwdDiff_iter_eq_zero_of_degree_lt (deg.trans_lt (lt_of_not_ge le))]
    rfl
  simp [z]

end WordBases.Pieces.WindowPoly
