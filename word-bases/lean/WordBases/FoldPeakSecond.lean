module
public import WordBases.FoldPeakInside

/-! Restrictions imposed by the next digit after a single advance at displacement two. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem out_follow (z : ℝ) (v : List ℕ) (hb : b ≤ i) (e : 0 < x) :
    out z i b 2 (x::v) =
      if i+1 < b+x then z^2*flow z (i+2) (b+x) (i+2+(i-b)) v else 0 := by
  rw [out,flip z (i+1) b,forced z _ _ _ (by omega)]
  split
  · next f =>
    rw [left_price z _ _ (by omega) f,sq,mul_assoc]
  rw [invalid z _ (by unfold fits;omega),mul_zero]

theorem out_miss (z : ℝ) (v : List ℕ) (hb : b < i) (e : 0 < x) (g : x ≤ 2) :
    out z i b 2 (x::v)=0 := by
  rw [out_follow z _ hb.le e,ite_eq_right (by omega)]

theorem out_three (h : Bound z v) (hz : Zone z) (hb : b ≤ i) :
    out z i b 2 (3::v) ≤ z^2*(z*cap z (v.length+2) 3) := by
  rw [out_follow z _ hb (by decide)]
  split
  · next p =>
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg z)
    rw [cap_succ]
    exact h.less hz (by omega) (by omega) (by omega)
  exact mul_nonneg (sq_nonneg z) (mul_nonneg hz.pos.le (hz.nonneg ..))

theorem out_long (h : Bound z v) (hz : Zone z) (e : 4 ≤ x) :
    out z i i 2 (x::v) ≤ z^2*cap z (v.length+2) 4 := by
  rw [out_follow z _ le_rfl (by omega),ite_eq_left (by omega),cap_succ]
  exact mul_le_mul_of_nonneg_left (h.raw hz (by omega)) (sq_nonneg _)

theorem out_low (hz : Zone z) (y : ℕ) (hb : b ≤ i) (e : 0 < x) (g : x ≤ 2) :
    out z i b 2 [x,y] ≤ z^2*z^2 := by
  rw [out_follow z _ hb e]
  split
  · next p =>
    exact mul_le_mul_of_nonneg_left
      ((single hz y).ready.le (by omega) (by omega)) (sq_nonneg _)
  exact mul_nonneg (sq_nonneg z) (sq_nonneg z)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
