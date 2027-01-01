module
public import WordBases.FoldGrowingInduction

/-! Control individual states separately, since the first occupied digit can itself use just one row. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def pointMass (α t : ℝ) (i a b : ℕ) (ls : List ℕ) :=
  stamp α ls * flow t i a b ls

theorem Lift.row (h : Lift z α t) (hw : 0 < w) (hx : 0 ≤ x)
    (d₀ : ∀ a b, pointMass α t (i+1) a b ls ≤ x) (a b : ℕ) :
    pointMass α t i a b (w::ls) ≤ z^2 * strip α t (i+1) i (a+b+w) ls + 2*α*z*x := by
  have hp : 0 < stamp α ls := pow_pos h.ap _
  have d₁ (a b : ℕ) : flow t (i+1) a b ls ≤ x/stamp α ls :=
    (le_div_iff₀' hp).mpr (d₀ a b)
  have f := row_step h.pos hw (div_nonneg hx hp.le) d₁ a b
  rw [pointMass]
  refine (mul_le_mul_of_nonneg_left f (h.stamp_nn _)).trans_eq ?_
  rw [stamp_cons α hw,← h.scale,strip,band]
  field_simp

theorem point_skip (α t : ℝ) (i a b l : ℕ) (ls : List ℕ) :
    pointMass α t i a b (List.replicate l 0 ++ ls)=pointMass α t (i+l) a b ls := by
  rw [pointMass,stamp_skip,zeros,pointMass]

theorem point_empty (e : occupied ls=0) (α t : ℝ) (i a b : ℕ) :
    pointMass α t i a b ls ≤ 1 := by
  have f : ls=List.replicate ls.length 0 ++ [] := by rw [List.append_nil]; exact count_zero e
  rw [f,point_skip,pointMass,stamp,occupied,mul_zero,pow_zero,one_mul,flow_nil]
  split <;> norm_num

theorem Lift.point_one (h : Lift z α t) (e : occupied ls=1) (i a b : ℕ) :
    pointMass α t i a b ls ≤ z^2+2*α*z := by
  obtain ⟨l,w,ys,hw,f,rfl⟩ := extract (show occupied ls=0+1 from e)
  rw [point_skip]
  refine (h.row hw zero_le_one (point_empty f α t (i+l+1)) a b).trans ?_
  rw [mul_one]
  exact add_le_add ((mul_le_mul_of_nonneg_left
    (strip_empty f _ _ _ _ _) (sq_nonneg z)).trans_eq (mul_one _)) le_rfl

theorem Light.cap_strip (p : Light n z) (a₀ : Lift z α t) (g : j < i)
    (f : i+ls.length=n) (s : ℕ) :
    strip α t i j s ls ≤ 9/8*roof (scaled n z) :=
  (Plain.cap (strip_bound p a₀ (occupied ls)).1 p g f rfl s).trans
    (mul_le_mul_of_nonneg_left (roof_mono (distance_nonneg z (by omega))
      (below_scaled z n j)) (by norm_num))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
