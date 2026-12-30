module
public import WordBases.FoldPeakEnvelope

/-! Monotonicity and recurrence with a zero extension past the boundary. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

theorem Zone.nonneg (h : Zone z) (n q : ℕ) : 0 ≤ cap z n q := by
  unfold cap
  split
  · exact (h.D_pos _).le
  exact le_rfl

theorem Zone.anti (h : Zone z) (n : ℕ) : Antitone (cap z n) := by
  intro p q hp
  by_cases e : q ≤ n
  · rw [cap, cap, ite_eq_left e, ite_eq_left (hp.trans e)]
    exact h.mono (by omega)
  rw [cap,ite_eq_right e]
  exact h.nonneg _ _

theorem cap_le (z : ℝ) (h : k ≤ n) : cap z n k = D z (n-k) :=
  by rw [cap,ite_eq_left h]

theorem cap_gt (z : ℝ) (h : n < k) : cap z n k = 0 :=
  by rw [cap,ite_eq_right (not_le.mpr h)]

theorem cap_succ (z : ℝ) (n k : ℕ) : cap z (n+1) (k+1) = cap z n k := by
  simp [cap]

theorem cap_zero (z : ℝ) (n : ℕ) : cap z n 0 = D z n := by simp [cap]

theorem Zone.cap_twice (h : Zone z) (n k : ℕ) :
    2*cap z n (k+2) ≤ cap z n k := by
  by_cases e : k+2 ≤ n
  · rw [cap_le z e, cap_le z (by omega),show n-k=n-(k+2)+2 by omega]
    exact h.double _
  rw [cap_gt z (by omega), mul_zero]
  exact h.nonneg _ _

theorem Zone.cap_next (h : Zone z) (e : k ≤ n) :
    cap z (n+2) k ≤ z^2 * (cap z (n+1) k + 2*cap z n k) := by
  rw [cap_le z (by omega),cap_le z (by omega),cap_le z e,
    show n+2-k=n-k+2 by omega,show n+1-k=n-k+1 by omega]
  exact h.D_next _

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
