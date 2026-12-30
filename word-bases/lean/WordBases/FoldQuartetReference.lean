module
public import WordBases.FoldQuartetChange

/-! The squared displacement is the only nonlinear correction when changing from the true weight to the reference weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem Expansion.short (h : Expansion n r z u v) : |offset n r z| ≤ 4*refWt n r := by
  have a := length_pos h.hn
  have p := h.pos
  have q := h.ref.1
  have g := advance_pos r
  let w := ((n:ℝ)-1)*(z+refWt n r)+advance r
  have wp : 0 < w := by unfold w;positivity
  have b : advance r ≤ 4 := by unfold advance; linarith only [(slope_bounds r).2]
  have k : |totalErr n r z| ≤ 4*scaled n z+16 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos a,abs_of_nonneg (sq_nonneg (advance r))]
    unfold scaled
    linarith only [mul_le_mul_of_nonneg_left h.rough a.le,pow_le_pow_left₀ g.le b 2]
  have d : |offset n r z| *w ≤ 4*scaled n z+16 := by
    rw [← abs_of_pos wp,← abs_mul]
    exact (congrArg abs (completed h.hn h.hr z)).trans_le k
  apply le_of_mul_le_mul_right _ wp
  refine d.trans ?_
  unfold w scaled
  linarith only [mul_pos a (mul_pos p (sub_pos.mpr h.earlier)),h.ref.2,h.left,mul_pos q g]

theorem Expansion.close (h : Expansion n r z u v) :
    |z-refWt n r| ≤ refWt n r^2 := by
  have d := (abs_le.mp h.short).1
  unfold offset at d
  change -(4*refWt n r) ≤ ((n:ℝ)-1)*(z-refWt n r)+advance r at d
  rw [abs_of_neg (sub_neg.mpr h.earlier)]
  apply le_of_mul_le_mul_left _ (length_pos h.hn)
  have b : advance r ≤ 4 := by unfold advance;linarith only [(slope_bounds r).2]
  linarith only [h.ref.2,h.small,h.left,d,b]

theorem Expansion.id (h : Expansion n r z u v) :
    2*junction r*offset n r z =
      refWt n r*totalErr n r z-refWt n r*offset n r z^2 := by
  have f := completed h.hn h.hr z
  change offset n r z*(((n:ℝ)-1)*(z+refWt n r)+advance r)=totalErr n r z at f
  rw [← f]
  have e : 2*junction r = refWt n r*
      (((n:ℝ)-1)*(z+refWt n r)+advance r-offset n r z) := by
    change _=refWt n r*(_-(((n:ℝ)-1)*(z-refWt n r)+advance r))
    linarith only [h.ref.2]
  rw [e]
  ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
