module
public import WordBases.FoldOrbitCoordinate

/-! The sign of the neighboring score difference is the sign of a single real coordinate minus the lower candidate. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def slope (n : ℕ) (z : ℝ) (a : ℕ) :=
  2*coeff n z+3*(skew n z+1-2*(axis n z-a))

theorem slope_pos (h : Zone n z) : 0 < slope n z (center n z) := by
  have g : (4:ℝ) / z=4*(1/z) := by ring
  have p := Nat.cast_nonneg (α := ℝ) n
  unfold slope coeff
  rw [g]
  linarith only [p,reciprocal h,(axis_floor h).2,(skew_spec h).1]

theorem factor (h : Zone n z) (e : n=a+b+a+1) :
    jumpTest z a b=z^2*((cut n z-a)*slope n z a) := by
  have p := h.pos
  have k : jumpTest z a b=z^2*(-6*(1/z)^2+4*((b:ℝ)-2*a)*(1/z)+
      ((2*(a:ℝ)-1)*b-2*(a:ℝ)^2)) := by
    unfold jumpTest
    field_simp
  rw [k]
  congr 1
  have g : (b:ℝ)=n-1-2*(a:ℝ) := by
    have p : (n:ℝ)=a+(b:ℝ)+a+1 := by exact_mod_cast e
    linarith only [p]
  have s := (skew_spec h).2
  rw [g,cut,offset,slope,axis]
  unfold coeff at *
  rw [show (4:ℝ)/z=4*(1/z) by ring] at s ⊢
  rw [show (2:ℝ)/z=2*(1/z) by ring]
  linarith only [s]

theorem compare (h : Zone n z) :
    jumpTest z (center n z) (gapSize n (center n z)) ≤ 0 ↔
      cut n z ≤ (center n z:ℝ) := by
  rw [factor h ((slots h).2.2 _ (Or.inl rfl)).2.2,
    ← not_lt, mul_pos_iff_of_pos_left (pow_pos h.pos 2),mul_pos_iff_of_pos_right (slope_pos h),
    sub_pos,not_lt]

theorem compare_right (h : Zone n z) :
    0 ≤ jumpTest z (center n z) (gapSize n (center n z)) ↔
      (center n z:ℝ) ≤ cut n z := by
  rw [factor h ((slots h).2.2 _ (Or.inl rfl)).2.2,
    mul_nonneg_iff_of_pos_left (pow_pos h.pos 2),mul_nonneg_iff_of_pos_right (slope_pos h),
    sub_nonneg]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
