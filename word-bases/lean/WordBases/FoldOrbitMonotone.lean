module
public import WordBases.FoldOrbitCoordinate

/-! The cut moves strictly forward. Its speed in reciprocal weight differs little from two thirds. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem coeff_lower (h : Zone n z) : 67/10*(1/z)^2 ≤ coeff n z := by
  have p : (1/z)^2*z^2=1 := by
    rw [← mul_pow,one_div_mul_cancel h.pos.ne']
    norm_num
  apply le_of_mul_le_mul_right _ (pow_pos h.pos 2)
  linarith only [p,(coeff_bounds h).1]

theorem transport (p : Zone n x) (q : Zone n y) :
    (2*coeff n x+3*(skew n x+skew n y))*(skew n x-skew n y)=
      (4*(1/x+1/y)-8*skew n y)*(1/x-1/y) := by
  have a := (skew_spec p).2
  have b := (skew_spec q).2
  unfold coeff at *
  rw [show (4:ℝ)/x=4*(1/x) by ring] at a ⊢
  rw [show (4:ℝ)/y=4*(1/y) by ring] at b
  linarith only [a,b]

theorem skew_change (p : Zone n x) (q : Zone n y) (e : x < y) :
    0 < skew n x-skew n y ∧ 16000*(skew n x-skew n y) < 1/x-1/y := by
  have a := (skew_spec p).1
  have b := (skew_spec q).1
  have r := reciprocal p
  have t := reciprocal q
  have v := one_div_lt_one_div_of_lt p.pos e
  have h : 0 < 2*coeff n x+3*(skew n x+skew n y) := by
    linarith only [coeff_lower p,sq_nonneg (1/x),a,b]
  have k : 0 < 4*(1/x+1/y)-8*skew n y := by linarith only [r,t,(skew_bounds q).2]
  have m : 16000*(4*(1/x+1/y)-8*skew n y) < 2*coeff n x+3*(skew n x+skew n y) := by
    linarith only [coeff_lower p,r,v,mul_nonneg (sub_nonneg.mpr r) (by linarith only [r] : 0 ≤ 1/x),a,b]
  have l := transport p q
  constructor
  · exact (mul_pos_iff_of_pos_left h).mp (l.symm ▸ mul_pos k (sub_pos.mpr v))
  apply lt_of_mul_lt_mul_left _ h.le
  linarith only [l,mul_lt_mul_of_pos_right m (sub_pos.mpr v)]

theorem cut_change (p : Zone n x) (q : Zone n y) (e : x < y) :
    63997/96000*(1/x-1/y) < cut n y-cut n x ∧
    cut n y-cut n x < 2/3*(1/x-1/y) := by
  obtain ⟨a,b⟩ := skew_change p q e
  unfold cut axis offset
  rw [show (2:ℝ)/x=2*(1/x) by ring,show (2:ℝ)/y=2*(1/y) by ring]
  constructor <;> linarith only [a,b]

theorem cut_strict (p : Zone n x) (q : Zone n y) (e : x < y) :
    cut n x < cut n y := by
  linarith only [(cut_change p q e).1,one_div_lt_one_div_of_lt p.pos e]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
