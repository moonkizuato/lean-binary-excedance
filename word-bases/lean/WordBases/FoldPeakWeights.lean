module
public import WordBases.FoldSpaceTables

/-! The all-twos value and the polynomial measuring its first competitor. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

def A (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z^2
  | n+2 => z^2 * (A z (n+1) + 2*A z n)

def P (z : ℝ) := z^4+2*z^2-2

theorem twos (z : ℝ) (i n : ℕ) :
    flow z i i i (List.replicate n 2) = A z n := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [flow_nil,A]
  | one => exact at_last z le_rfl le_rfl (by omega)
  | more n h j =>
    rw [List.replicate_succ,List.replicate_succ,twos_recur,← List.replicate_succ,
        j,h,A]
    ring

theorem value (z : ℝ) (n : ℕ) :
    Spacing.mass z (List.replicate n 2) = A z n := by
  rw [mass_flow,twos]

theorem positive (hz : 0 < z) (n : ℕ) : 0 < A z n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A]
  | one => exact pow_pos hz 2
  | more n h j => rw [A]; positivity

structure Zone (z : ℝ) : Prop where
  pos : 0 < z
  upper : z ≤ 1
  poly : 0 ≤ P z

theorem Zone.sq (h : Zone z) : z^2 ≤ 1 := by
  nlinarith [h.pos,h.upper]

theorem Zone.base (h : Zone z) : 17/20 < z := by
  by_contra! e
  have e₂ : z^2 ≤ (17/20:ℝ)^2 := by nlinarith [h.pos]
  have e₄ : z^4 ≤ (17/20:ℝ)^4 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg z) e₂ 2
  have q := h.poly
  unfold P at q
  linarith

theorem Zone.two (h : Zone z) : 2 ≤ A z 2 := by
  have q := h.poly
  unfold P at q
  simp only [A]
  linarith

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
