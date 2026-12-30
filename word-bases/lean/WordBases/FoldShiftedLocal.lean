module
public import WordBases.FoldShiftedLast

/-! The exact cost of one interior step after bounding the contribution with two consecutive single-row choices. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem local_bound (p : Fine B n z) (hw : 0 < w) (hb : 0 < b) (e : i+1+l=k)
    (g : k+1+ls.length=n) (a : 0 < #(core s j i)) (c : 0 < #(core (s+w) i k)) :
    band z i j s (w::(List.replicate l 0 ++ b::ls)) ≤
      slots z s j i * band z k i (s+w) (b::ls) +
      4*z*ceiling B*(debt z s j i+debt z (s+w) i k) + 4*z^2*ceiling B := by
  have v := band_bound p.toRegime g k (s+w+b) (by omega)
  have f := (estimate p.toRegime g).full (s+w+b)
  have u := residual_pair p.pos hb e a c v f
  rw [band_split z hw,band_skip,e,slots,debt,debt]
  linarith only [mul_le_mul_of_nonneg_left u p.pos.le]

theorem transfer (p : Fine B n z) (hw : 0 < w) (hb : 0 < b) (e : i+1+l=k)
    (g : k+1+ls.length=n) (a : 0 < #(core s j i)) (c : 0 < #(core (s+w) i k))
    (left : reserve B/ceiling B ≤ slots z s j i)
    (right : 2*reserve B ≤ band z k i (s+w) (b::ls)) (hc : 0 ≤ C) :
    band z i j s (w::(List.replicate l 0 ++ b::ls)) +
      C*band z k i (s+w) (b::ls) + reserve B*debt z s j i ≤
      (((i-j:ℕ):ℝ)*z^2+C)*(band z k i (s+w) (b::ls)+reserve B*debt z (s+w) i k)
      +4*z^2*ceiling B := by
  have v := local_bound p hw hb e g a c
  have u := pay p (debt_nn z s j i) (debt_nn z (s+w) i k) hc left right
  rw [slots_debt] at u
  linarith only [v,u]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
