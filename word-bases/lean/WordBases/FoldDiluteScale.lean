module
public import WordBases.FoldDiluteBuffer

/-! Parameters for the joint limit. The length may grow without bound at fixed upper bound for n times the squared weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open SparseEnds

structure Regime (B n : ℕ) (z : ℝ) : Prop where
  pos : 0 < z
  bound : 0 < B
  size : (n:ℝ)*z^2 ≤ B
  small : 4*z*ceiling B ≤ 1

theorem Regime.low (h : Regime B n z) : z ≤ 1/4 := by
  linarith only [h.small,mul_le_mul_of_nonneg_left (one_le_ceiling B) h.pos.le]

theorem Regime.le (h : Regime B n z) (i : ℕ) :
    SparseEnds.distance z n i ≤ B := by
  have p : ((n:ℝ)-1-i) ≤ n := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  exact (mul_le_mul_of_nonneg_right p (sq_nonneg z)).trans h.size

theorem Regime.capped (h : Regime B n z) (g : i < n) :
    cushion B (SparseEnds.distance z n i) ≤ ceiling B :=
  cushion_le h.bound (distance_nonneg z g) (h.le i)

theorem Regime.absorb (h : Regime B n z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : x ≤ B) :
    y*cushion B x+2*z*ceiling B ≤ cushion B (x+y) := by
  apply le_trans _ (cushion_step h.bound hx hy e)
  linarith only [h.small]

theorem Regime.advance (h : Regime B n z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : x ≤ B) (k : ℕ) :
    y*(term x k+2*z*ceiling B*cushion B x)+2*z*ceiling B ≤
      term (x+y) (k+1)+2*z*ceiling B*cushion B (x+y) := by
  have f := mul_le_mul_of_nonneg_left (cushion_step h.bound hx hy e)
    (show 0 ≤ 2*z*ceiling B from mul_nonneg (mul_nonneg (by norm_num) h.pos.le) (ceiling_pos B).le)
  linarith only [f,product_step hx hy k]

theorem full_distance (z : ℝ) (n i : ℕ) :
    SparseEnds.distance z n i + ((i+1:ℕ):ℝ)*z^2 = (n:ℝ)*z^2 := by
  rw [SparseEnds.distance]
  push_cast
  ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
