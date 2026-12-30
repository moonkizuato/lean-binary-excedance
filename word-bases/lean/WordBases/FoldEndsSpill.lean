module
public import WordBases.FoldEndsLinks

/-! The total contribution of all one-sided jumps is controlled by the loss in the double step. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def spill (z : ℝ) (i j a b : ℕ) :=
  ∑ p ∈ antidiagonal a, ∑ r ∈ antidiagonal b,
    if arrow i j p r then border z 0 p * border z 0 r else 0

theorem spill_step (hz : 0 < z) {p r : State} (hp : 0 < p.1+p.2) (hr : 0 < r.1+r.2) (i j : ℕ) :
    (if arrow i j p r then border z 0 p * border z 0 r else 0) ≤
      z^2*(if arrow i j p r then border z 0 p else 0) +
      (if outerPoint p then (if arrow i j p r then z^2 else 0) else 0) +
      (if outerPoint r then (if arrow i j p r then z^3 else 0) else 0) := by
  rw [border_eq z hp,border_eq z hr]
  split_ifs <;> linarith only [sq_nonneg z,pow_pos hz 3,pow_pos hz 4]

theorem spill_bound (hz : 0 < z) (ha : 0 < a) (hb : 0 < b) (i j : ℕ) :
    spill z i j a b ≤ z^2*fringe z i a + 2*z^2 + 4*z^3 := by
  refine le_trans ?_ (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (tail_arrow hz i j a b) (sq_nonneg z)) (left_outer z i j a b))
    (right_outer hz i j a b))
  simp only [spill,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun p hp => sum_le_sum (fun r hr => ?_))
  exact spill_step hz (by rw [mem_antidiagonal.mp hp];exact ha)
    (by rw [mem_antidiagonal.mp hr];exact hb) i j

theorem spill_zero (z : ℝ) (h : a ≤ i) (j b : ℕ) : spill z i j a b=0 := by
  refine sum_eq_zero (fun p hp => sum_eq_zero (fun r _ => ite_eq_right ?_))
  have t := mem_antidiagonal.mp hp
  exact fun e => e.1 (by unfold ready;omega)

theorem spill_short (hz : 0 < z) (low : z ≤ 1/32) (e : i < a) (hb : 0 < b) (j : ℕ) :
    spill z i j a b < z * (6/5) * (rate z i - inside z i a) := by
  have p := spill_bound hz (by omega : 0 < a) hb i j
  have q := fringe_eq z e
  have u := inside_short z e
  have h : 0 < z * (6/5 - 2*z) := mul_pos hz (by linarith)
  rw [rate]
  linarith only [p, congrArg (fun x => z^2*x) q, mul_le_mul_of_nonneg_left u h.le,
    mul_le_mul_of_nonneg_right low (sq_nonneg z), pow_pos hz 2]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
