module
public import WordBases.FoldPeakGeneral

/-! A single lag gains an extra factor. Displacements zero, one, three and higher. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem lag_thin (h : Bound z v) (hz : Zone z) (ha : a < i) (hw : 0 < w)
    (e : w ≤ (i-a)+(i-i)+1) :
    flow z i a i (w::v) ≤ row z (v.length+1) .short := by
  rw [thin z _ hw e,row,mul_add]
  by_cases q : w=1
  · rw [invalid (a:=a) z _ (by unfold fits;omega),add_comm (0:ℝ)]
    exact add_le_add (h.outer hz ha.le (by omega) hw) (mul_nonneg (sq_nonneg _) (hz.nonneg ..))
  exact add_le_add (h.outer hz le_rfl (by omega) hw) (h.outer hz ha.le (by omega) hw)

theorem lag_odd (h : Bound z v) (hz : Zone z) (ha : a < i)
    (e : w=(i-a)+(i-i)+3) :
    flow z i a i (w::v) ≤ row z (v.length+1) .odd := by
  rw [split_three z _ ha.le le_rfl e,row]
  have p := h.out_le hz ha.le (show 4 ≤ 3+(i-a) by omega) (by omega)
  have q := h.out_le hz (le_refl i) (show 3 ≤ 3+(i-i) by omega) (by omega)
  have r := h.less (i:=i) (a:=i+2) (b:=i+1) (q:=2) hz (by omega) (by omega) (by omega)
  linarith [mul_le_mul_of_nonneg_left r (sq_nonneg z)]

theorem lag_even (h : Bound z v) (hz : Zone z) (ha : a < i)
    (e : w=(i-a)+(i-i)+4) :
    flow z i a i (w::v) ≤ row z (v.length+1) .even := by
  rw [split_four z _ ha.le le_rfl e,row]
  have p := h.out_le hz ha.le (show 5 ≤ 4+(i-a) by omega) (by omega)
  have q := h.out_le hz (le_refl i) (show 4 ≤ 4+(i-i) by omega) (by omega)
  have r := h.less (i:=i) (a:=i+3) (b:=i+1) (q:=3) hz (by omega) (by omega) (by omega)
  have s := h.raw (i:=i) (a:=i+2) (b:=i+2) (q:=2) hz (by omega)
  linarith [mul_le_mul_of_nonneg_left r (sq_nonneg z),mul_le_mul_of_nonneg_left s (sq_nonneg z)]

theorem lag_far (h : Bound z v) (hz : Zone z) (ha : a < i)
    (g : 5 ≤ d) (e : w=(i-a)+(i-i)+d) :
    flow z i a i (w::v) ≤ row z (v.length+1) .far := by
  refine (h.wide hz ha.le le_rfl (by omega : 2≤d) e).trans ?_
  refine (mul_le_mul_of_nonneg_left (hz.budget_le _ (by omega) g) (sq_nonneg z)).trans ?_
  simp [row,budget,price,sum_range_succ]
  exact le_of_eq (by ring)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
