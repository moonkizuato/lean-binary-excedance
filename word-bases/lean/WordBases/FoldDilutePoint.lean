module
public import WordBases.FoldDiluteScale

/-! One positive site can use a single row. With at least two sites the single-state bound is quadratic in the weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

def single (B : ℕ) (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 3*z
  | _+2 => (ceiling B+6)*z^2

theorem single_nn (B : ℕ) (hz : 0 < z) (k : ℕ) : 0 ≤ single B z k := by
  have := ceiling_pos B
  match k with
  | 0 | 1 | _+2 => rw [single];positivity

theorem Regime.single_step (h : Regime B n z) (k : ℕ) :
    z^2*ceiling B+2*z*single B z k ≤ single B z (k+1) := by
  have hz := h.pos
  have p : 2*z*(ceiling B+6) ≤ 6 := by linarith only [h.small,h.low]
  match k with
  | 0 =>
    rw [single,single]
    linarith only [hz,mul_le_mul_of_nonneg_right h.small hz.le]
  | 1 =>
    rw [single,single]
    exact le_of_eq (by ring)
  | k+2 =>
    rw [single,single]
    linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg z)]

open SparseEnds Moment

structure Estimate (B n : ℕ) (z : ℝ) (i : ℕ) (ls : List ℕ) : Prop where
  full : ∀ s, SparseEnds.volume z i ls (antidiagonal s) ≤ ceiling B
  bound : ∀ j, j < i → ∀ s,
    SparseEnds.volume z i ls (SparseEnds.cut s j) ≤ cushion B (SparseEnds.distance z n j)
  main : ∀ j, j < i → ∀ s,
    SparseEnds.volume z i ls (SparseEnds.cut s j) ≤ term (SparseEnds.distance z n j) (occupied ls) +
      2*z*ceiling B*cushion B (SparseEnds.distance z n j)
  row : ∀ a b, flow z i a b ls ≤ single B z (occupied ls)

theorem Estimate.initial (h : Regime B n z) : Estimate B n z n [] := by
  have hz := h.pos
  have hb := ceiling_pos B
  constructor
  · exact fun _ => (empty_volume ..).trans (one_le_ceiling B)
  · exact fun _ e _ => (empty_volume ..).trans (cushion_ge (distance_nonneg z e) _)
  · intro j e s
    rw [occupied,term_zero]
    have o := (zero_le_one.trans (cushion_ge (distance_nonneg z e) B))
    exact (empty_volume ..).trans (le_add_of_nonneg_right (by positivity))
  intro a b
  rw [flow_nil,occupied,single]
  split <;> norm_num

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
