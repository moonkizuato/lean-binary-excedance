module
public import WordBases.FoldEndsDecompose

/-! A bilinear estimate excludes a boundary digit that crosses the middle position. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem rectangle {A S : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (f : x ≤ A) (g : y ≤ B)
    (p : 6/5 * (A+B) ≤ S) (q : A*B ≤ S) :
    x*y + 6/5*(A-x) + 6/5*(B-y) ≤ S := by
  rcases le_or_gt x (6/5) with e|e
  · linarith only [p,hx,mul_le_mul_of_nonneg_right e hy]
  rcases le_or_gt y (6/5) with h|h
  · linarith only [p,hy,mul_le_mul_of_nonneg_left h hx]
  linarith only [q,mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr f),
    mul_le_mul_of_nonneg_right (e.le.trans f) (sub_nonneg.mpr g)]

theorem table_short (hz : 0 < z) (low : z ≤ 1/32) (ha : 0 < a) (hb : 0 < b)
    (cross : i < a ∨ j < b)
    (p : 6/5 * (rate z i + rate z j) ≤ B) (q : rate z i * rate z j ≤ B)
    (l k : ℕ) : table z l k i j a b < z^2*B := by
  apply lt_of_le_of_lt (table_le hz ha hb l k i j)
  rw [decompose]
  have h : z ≤ 1 := by linarith
  have u := rectangle (inside_nn hz i a) (inside_nn hz j b)
    (inside_le hz h ha i) (inside_le hz h hb j) p q
  have s := mul_le_mul_of_nonneg_left u (sq_nonneg z)
  rcases cross with g|g
  · linarith only [s,mul_lt_mul_of_pos_left (spill_short hz low g hb j) hz,
      mul_le_mul_of_nonneg_left (spill_cost hz low hb ha j i) hz.le]
  linarith only [s,mul_lt_mul_of_pos_left (spill_short hz low g ha i) hz,
    mul_le_mul_of_nonneg_left (spill_cost hz low ha hb i j) hz.le]

def Window (z : ℝ) (n : ℕ) := ((n:ℝ)-1)*z^2 ≤ 11/2

theorem Window.rates (h : Window z n) (low : z ≤ 1/32) (g : i+1+j=n) :
    6/5 * (rate z i + rate z j) ≤ side z n := by
  have e : (i:ℝ)+1+j=n := by exact_mod_cast g
  unfold Window at h
  unfold side rate
  linarith only [h,low,congrArg (fun x => x*z^2) e,sq_nonneg z]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
