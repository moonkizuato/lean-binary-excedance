module
public import WordBases.FoldEndsCubes

/-! Three simultaneous estimates. The parameter x is the remaining distance times the square of the weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def restricted (z : ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x+2*z
  | 2 => x^2/4+27*z
  | _+3 => cubic x

def whole : ℕ → ℝ
  | 0 => 1
  | _+1 => 8

def point (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 3*z
  | _+2 => 12*z^2

theorem point_nn (hz : 0 < z) (k : ℕ) : 0 ≤ point z k := by
  unfold point
  split <;> positivity

theorem restricted_le (low : z ≤ 1/512) (hx : 0 ≤ x) (h : x ≤ 11/2) (k : ℕ) :
    restricted z x k ≤ 8 := by
  have g := cubic_lt hx h
  have q : x^2 ≤ (11/2:ℝ)^2 := by nlinarith
  unfold restricted
  split <;> linarith

theorem restrict_step (hz : 0 < z) (low : z ≤ 1/512) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : x+y ≤ 11/2) (k : ℕ) :
    y*restricted z x k + 2*z*whole k ≤ restricted z (x+y) (k+1) := by
  match k with
  | 0 =>
    rw [restricted,whole,restricted]
    linarith
  | 1 =>
    rw [restricted,whole,restricted]
    linarith [sq_nonneg (x-y),mul_le_mul_of_nonneg_right (show y ≤ 11/2 by linarith) hz.le]
  | 2 => exact cubic_base low hx hy
  | _+3 => exact cubic_next low hx hy e

theorem whole_step (hz : 0 < z) (low : z ≤ 1/512) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : x+y ≤ 551/100) (k : ℕ) :
    y*restricted z x k + 2*z*whole k ≤ whole (k+1) := by
  have r : y*z ≤ (551/100)*(1/512) :=
    mul_le_mul (by linarith) low hz.le (by norm_num)
  have h := pow_le_pow_left₀ (add_nonneg hx hy) e 3
  have g : y*x^2/4 ≤ 25/4 := by linarith [am_three hx hy]
  match k with
  | 0 => rw [restricted,whole,whole];linarith
  | 1 => rw [restricted,whole,whole];nlinarith [sq_nonneg (x-y)]
  | 2 => rw [restricted,whole,whole];linarith
  | _+3 =>
    rw [restricted,whole,whole,cubic]
    linarith only [mul_le_mul_of_nonneg_right g hx,e,hy,low]

theorem point_step (hz : 0 < z) (low : z ≤ 1/512) (hx : 0 ≤ x) (h : x ≤ 11/2)
    (k : ℕ) :
    z^2*restricted z x k+2*z*point z k ≤ point z (k+1) := by
  match k with
  | 0 => rw [restricted,point,point];nlinarith
  | 1 =>
    rw [restricted,point,point]
    linarith only [mul_le_mul_of_nonneg_right (show x+2*z ≤ 6 by linarith) (sq_nonneg z)]
  | k+2 =>
    rw [point,point]
    linarith only [mul_le_mul_of_nonneg_left (restricted_le low hx h (k+2)) (sq_nonneg z),
      mul_le_mul_of_nonneg_right low (sq_nonneg z),sq_nonneg z]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
