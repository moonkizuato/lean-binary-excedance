module
public import WordBases.FoldAdvanceMajorant

/-! Cancel the signed rounding error before comparing powers. The relative loss in this lower bound has no rank factor. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem two_powers_exact (hz : 0 < z) (hx : 0 < x) (hy : 0 ≤ y) (m : ℕ)
    (q : y ≤ x) (d : ((m:ℝ)+2)*(x-y)=D) (e : D ≤ 4*z) :
    x^(m+2) ≤ y^(m+2)+D*y^(m+1)+16*z^2*x^m := by
  have v := power_gap hx hy (m+1) (by push_cast;linarith only [d] :
    ((↑(m+1:ℕ):ℝ)+1)*(x-y) ≤ D)
  have a := power_gap hx hy m (show ((m:ℝ)+1)*(x-y) ≤ 4*z by linarith only [d,e,q])
  have t : 0 ≤ D := d ▸ mul_nonneg (by positivity) (sub_nonneg.mpr q)
  linarith only [v,mul_le_mul_of_nonneg_left a t,
    mul_le_mul_of_nonneg_right e (show 0 ≤ z*x^m by positivity)]

theorem power_charge (hx : 2 ≤ x) (hy : 0 ≤ y) (q : y ≤ x) (m : ℕ) :
    2*y^(m+1)+16*x^m ≤ 5*x^(m+2) := by
  have h := hy.trans q
  have s := mul_le_mul_of_nonneg_right hx (pow_nonneg h (m+1))
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx 2)
    (pow_nonneg h m)
  rw [← pow_succ'] at s
  rw [mul_comm (x^2),← pow_add] at v
  linarith only [s,v,pow_le_pow_left₀ hy q (m+1)]

theorem round_product (hz : 0 < z) (hx : 2 ≤ x) (hy : 0 ≤ y) (m : ℕ)
    (hu : y ≤ u) (hv : y ≤ v)
    (d : ((m:ℝ)+2)*(x-y)=u+v-2*y+2*z^2) (e : u+v-2*y+2*z^2 ≤ 4*z) :
    (1-5*z^2)*x^(m+2) ≤ u*v*y^m := by
  have q : y ≤ x := by
    by_contra! h
    have a := mul_neg_of_pos_of_neg (by positivity : 0 < (m:ℝ)+2) (sub_neg.mpr h)
    linarith only [a,d,hu,hv,sq_nonneg z]
  have t := two_powers_exact hz (by linarith only [hx] : 0 < x) hy m q d e
  have b := mul_le_mul_of_nonneg_left (power_charge hx hy q m) (sq_nonneg z)
  have g := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
    (pow_nonneg hy m)
  rw [pow_succ' y (m+1),pow_succ' y m] at t
  rw [pow_succ' y m] at b
  linarith only [t,b,g]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
