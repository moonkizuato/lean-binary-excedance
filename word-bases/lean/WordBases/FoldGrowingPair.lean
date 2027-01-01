module
public import WordBases.FoldGrowingLift

/-! Two consecutive positive sites preserve the old cut in the double error term. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem Lift.pair (a₀ : Lift z α t) (hw : 0 < w) (hb : 0 < b) (hj : j < i)
    (e : i+1+l=k) (p : 0 < #(core s j i)) (q₁ : 0 < #(core (s+w) i k)) (ls : List ℕ) :
    strip α t i j s (w::(List.replicate l 0 ++ b::ls)) ≤
      slots z s j i * strip α t k i (s+w) (b::ls) +
      4*α*z*(debt z s j i+debt z (s+w) i k)*strip α t (k+1) k (s+w+b) ls +
      4*(α*z)^2*strip α t (k+1) j (s+w+b) ls := by
  rw [strip,band_split t hw,band_skip,e]
  have h := kept_pair a₀.pos hb hj e p q₁ ls
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h a₀.pos.le)) (a₀.stamp_nn _)).trans_eq ?_
  rw [strip,strip,strip,stamp_cons α hw,stamp_skip,stamp_cons α hb,← a₀.scale,slots,debt,debt]
  ring

theorem Lift.pair_le (a₀ : Lift z α t) (hw : 0 < w) (hb : 0 < b) (hj : j < i)
    (e : i+1+l=k) (p : 0 < #(core s j i)) (q₁ : 0 < #(core (s+w) i k)) (ls : List ℕ) :
    strip α t i j s (w::(List.replicate l 0 ++ b::ls)) ≤
      slots z s j i * strip α t k i (s+w) (b::ls) +
      8*z*(debt z s j i+debt z (s+w) i k)*strip α t (k+1) k (s+w+b) ls +
      16*z^2*strip α t (k+1) j (s+w+b) ls := by
  have v := mul_le_mul_of_nonneg_right a₀.upper a₀.zp.le
  have x := mul_pos a₀.ap a₀.zp
  refine (a₀.pair hw hb hj e p q₁ ls).trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 4*α*z ≤ 8*z by linarith only [v]) (add_nonneg (debt_nn ..) (debt_nn ..)))
      (a₀.strip_nn ..)
  exact mul_le_mul_of_nonneg_right
    (show 4*(α*z)^2 ≤ 16*z^2 by linarith only [pow_le_pow_left₀ x.le v 2]) (a₀.strip_nn ..)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
