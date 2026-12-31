module
public import WordBases.FoldQuartetTheorem

/-! An explicit rounding coordinate for the two symmetric candidates. The square root is taken in the positive reals. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def axis (n : ℕ) (z : ℝ) := ((n:ℝ)-2/z)/3

def coeff (n : ℕ) (z : ℝ) := (n:ℝ)-3+4/z

def skew (n : ℕ) (z : ℝ) :=
  (root 2 (coeff n z^2+3*(4*(1/z)^2-1))-coeff n z)/3

def offset (n : ℕ) (z : ℝ) := (1-skew n z)/2

def cut (n : ℕ) (z : ℝ) := axis n z-offset n z

theorem axis_floor (h : Zone n z) :
    (center n z:ℝ) ≤ axis n z ∧ axis n z < (center n z:ℝ)+1 := by
  obtain ⟨l,r⟩ := center_bracket h
  have e : axis n z*z^2=mid n z-2*z+z^2 := by
    unfold axis mid scaled
    have p := h.pos
    field_simp
    ring
  unfold rate at l r
  have p := pow_pos h.pos 2
  constructor
  · apply le_of_mul_le_mul_right _ p
    rw [e]
    linarith only [l]
  apply lt_of_mul_lt_mul_right _ p.le
  rw [e]
  linarith only [r]

theorem coeff_scale (h : Zone n z) :
    coeff n z*z^2=scaled n z+4*z-2*z^2 := by
  unfold coeff scaled
  have p := h.pos
  field_simp
  ring

theorem coeff_bounds (h : Zone n z) :
    6749/1000 ≤ coeff n z*z^2 ∧ coeff n z*z^2 ≤ 67514/10000 := by
  rw [coeff_scale h]
  constructor
  · nlinarith only [h.left,mul_nonneg h.pos.le (sub_nonneg.mpr h.down)]
  linarith only [h.low,h.right,sq_nonneg z]

theorem reciprocal (h : Zone n z) : 10000 ≤ 1/z :=
  (le_div_iff₀ h.pos).mpr (by linarith only [h.low])

theorem skew_spec (h : Zone n z) :
    0 < skew n z ∧ 3*skew n z^2+2*coeff n z*skew n z=4*(1/z)^2-1 := by
  have e : 0 < 4*(1/z)^2-1 := by nlinarith only [reciprocal h]
  obtain ⟨a,b⟩ := root_spec (by decide : 0 < 2)
    (show 0 < coeff n z^2+3*(4*(1/z)^2-1) by positivity)
  unfold skew
  constructor
  · apply div_pos _ (by norm_num)
    apply sub_pos.mpr
    nlinarith only [a,b,e]
  linarith only [b]

theorem skew_scaled (h : Zone n z) :
    3*z^2*skew n z^2+2*(coeff n z*z^2)*skew n z=4-z^2 := by
  have e := congrArg (fun t : ℝ => t*z^2) (skew_spec h).2
  have p : (1/z)^2*z^2=1 := by
    rw [← mul_pow,one_div_mul_cancel h.pos.ne']
    norm_num
  linarith only [e,p]

theorem skew_bounds (h : Zone n z) : 2962/10000 < skew n z ∧ skew n z < 2964/10000 := by
  obtain ⟨a,b⟩ := coeff_bounds h
  have p := (skew_spec h).1
  have e := skew_scaled h
  have up : skew n z < 2964/10000 := by
    linarith only [e,mul_le_mul_of_nonneg_right a p.le,sq_nonneg z,
      mul_nonneg (sq_nonneg z) (sq_nonneg (skew n z))]
  have r : skew n z^2 ≤ 1 := by nlinarith only [p,up]
  exact ⟨by linarith only [e,h.square,mul_le_mul_of_nonneg_right b p.le,
    mul_le_mul_of_nonneg_left r (sq_nonneg z)],up⟩

theorem offset_bounds (h : Zone n z) :
    3518/10000 < offset n z ∧ offset n z < 3519/10000 := by
  unfold offset
  constructor <;> linarith only [(skew_bounds h).1,(skew_bounds h).2]

theorem cut_pos (h : Zone n z) : 0 < cut n z := by
  have e : (1:ℝ) ≤ center n z := by exact_mod_cast (slots h).1
  unfold cut
  linarith only [e,(axis_floor h).1,(offset_bounds h).2]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
