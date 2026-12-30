module
public import WordBases.FoldPeakCaps

/-! Eight one-lag estimates, closed under the all-twos recurrence. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

/-- The eight lag estimates are indexed by triples of booleans. -/
abbrev Row := Bool × Bool × Bool

abbrev Row.zero : Row := (false, false, false)
abbrev Row.short : Row := (false, false, true)
abbrev Row.stall : Row := (false, true, false)
abbrev Row.three : Row := (false, true, true)
abbrev Row.long : Row := (true, false, false)
abbrev Row.odd : Row := (true, false, true)
abbrev Row.even : Row := (true, true, false)
abbrev Row.far : Row := (true, true, true)

def row (z : ℝ) (n : ℕ) : Row → ℝ
  | (false, false, false) => (cap z n 1)
  | (false, false, true) => z^2*((cap z n 1)+(cap z n 2))
  | (false, true, false) => z^2*(2*(cap z n 2)+(cap z n 3))
  | (false, true, true) => z^2*((cap z n 1)+2*z*(cap z n 3))
  | (true, false, false) => z^2*((cap z n 1)+(cap z n 3)+(cap z n 4))
  | (true, false, true) => z^2*(2*z*(cap z n 2)+(cap z n 3)+(cap z n 4))
  | (true, true, false) => z^2*((cap z n 2)+2*z*(cap z n 3)+(cap z n 4)+(cap z n 5))
  | (true, true, true) => z^2*(2*(cap z n 3)+2*(cap z n 4)+2*(cap z n 5))

theorem Zone.row_step (h : Zone z) (e : 5 ≤ n) (r : Row) :
    row z (n+2) r ≤ z^2 * (row z (n+1) r + 2*row z n r) := by
  have hz := h.pos
  have a := h.cap_next (show 1≤n by omega)
  have b := h.cap_next (show 2≤n by omega)
  have c := h.cap_next (show 3≤n by omega)
  have d := h.cap_next (show 4≤n by omega)
  have f := h.cap_next (show 5≤n by omega)
  have zb := mul_le_mul_of_nonneg_left b hz.le
  have zc := mul_le_mul_of_nonneg_left c hz.le
  rcases r with ⟨_|_, _|_, _|_⟩
  · exact a
  all_goals
    simp only [row]
    have p := sq_nonneg z
    linarith only [mul_le_mul_of_nonneg_left a p,mul_le_mul_of_nonneg_left b p,
      mul_le_mul_of_nonneg_left c p,mul_le_mul_of_nonneg_left d p,
      mul_le_mul_of_nonneg_left f p,mul_le_mul_of_nonneg_left zb p,
      mul_le_mul_of_nonneg_left zc p]

theorem Saving.next (hz : 0 < z) (l : Saving z n B) (r : Saving z (n+1) C) :
    Saving z (n+2) (z^2*(C+2*B)) := by
  constructor
  · rw [A,← mul_assoc,mul_comm z (z^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [l.1,r.1]) (sq_nonneg _)
  rw [A,← mul_assoc,mul_comm (2*z) (z^2),mul_assoc]
  exact mul_lt_mul_of_pos_left (by linarith [l.2,r.2]) (pow_pos hz _)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
