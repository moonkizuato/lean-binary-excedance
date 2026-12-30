module
public import WordBases.FoldPeakStarts

/-! Envelope for the length left after a forced continuation. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

def D (z : ℝ) (n : ℕ) := if n=1 then 1 else A z n

def cap (z : ℝ) (n q : ℕ) := if q ≤ n then D z (n-q) else 0

theorem D_zero (z : ℝ) : D z 0 = 1 := by simp [D,A]

theorem D_one (z : ℝ) : D z 1 = 1 := by simp [D]

theorem D_eq (z : ℝ) (e : 2 ≤ n) : D z n = A z n := by
  rw [D,ite_eq_right (by omega)]

theorem Zone.major (h : Zone z) (n : ℕ) : A z n ≤ D z n := by
  by_cases e : n=1
  · rw [e,D_one,A]
    exact h.sq
  · rw [D,ite_eq_right e]

theorem Zone.D_pos (h : Zone z) (n : ℕ) : 0 < D z n :=
  (positive h.pos n).trans_le (h.major _)

theorem Zone.D_next (h : Zone z) (n : ℕ) :
    D z (n+2) ≤ z^2*(D z (n+1)+2*D z n) := by
  rw [D_eq z (by omega), A]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  linarith [h.major n,h.major (n+1)]

theorem D_recur (z : ℝ) (n : ℕ) :
    D z (n+4) = z^2*(D z (n+3)+2*D z (n+2)) := by
  rw [D_eq z (by omega),D_eq z (by omega),D_eq z (by omega),A]

theorem Zone.strict_step (h : Zone z) (n : ℕ) : D z (n+1) < D z (n+2) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [D_one]; linarith [h.two,D_eq z (show 2≤2 by omega)]
  | one => rw [D_eq z (by omega),D_eq z (by omega)]; exact h.start.2.2.1
  | more n ih jh =>
    refine lt_of_le_of_lt (h.D_next (n+1)) ?_
    rw [D_recur]
    exact mul_lt_mul_of_pos_left (by linarith) (pow_pos h.pos _)

theorem Zone.mono (h : Zone z) : Monotone (D z) := by
  apply monotone_nat_of_le_succ
  rintro (_|n)
  · rw [D_one,D_zero]
  exact (h.strict_step n).le

theorem Zone.strict_two (h : Zone z) (n : ℕ) : 2*D z (n+1) < D z (n+3) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [D_one,D_eq z (by omega),mul_one]; exact h.start.1
  | one => rw [D_eq z (by omega),D_eq z (by omega)]; exact h.start.2.1
  | more n ih jh =>
    calc
      _ ≤ 2*(z^2*(D z (n+2)+2*D z (n+1))) := by linarith [h.D_next (n+1)]
      _ = z^2*(2*D z (n+2)+2*(2*D z (n+1))) := by ring
      _ < _ := by
        rw [D_recur z (n+1)]
        exact mul_lt_mul_of_pos_left (by linarith) (pow_pos h.pos _)

theorem Zone.double (h : Zone z) (n : ℕ) : 2*D z n ≤ D z (n+2) := by
  cases n with
  | zero => rw [D_zero,mul_one,D_eq z (by omega)]; exact h.two
  | succ n => exact (h.strict_two n).le

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
