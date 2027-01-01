module
public import WordBases.FoldGrowingRow

/-! The first move has a bounded relative cost even when the number of later sites grows. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def rowCost (α : ℝ) := 2+4*α^2

theorem rowCost_pos (α : ℝ) : 0 < rowCost α := by unfold rowCost; positivity

theorem Lift.rowCost_bounds (a₀ : Lift z α t) : 6 ≤ rowCost α ∧ rowCost α ≤ 18 := by
  unfold rowCost
  constructor
  · linarith only [pow_le_pow_left₀ zero_le_one a₀.lower 2]
  linarith only [pow_le_pow_left₀ a₀.ap.le a₀.upper 2]

theorem Light.row_low (p : Light n z) (a₀ : Lift z α t) : 2*α*z ≤ 1/32 :=
  by linarith only [mul_le_mul_of_nonneg_right a₀.upper p.pos.le,p.low]

theorem Light.row_two (p : Light n z) (a₀ : Lift z α t) (h : 1 ≤ H)
    (g : A ≤ 9/8*H) :
    z^2*A+2*α*z*(z^2+2*α*z) ≤ rowCost α*z^2*H := by
  have b : A+2*α*z+4*α^2 ≤ rowCost α*H := by
    unfold rowCost
    linarith only [g,p.row_low a₀,h,mul_le_mul_of_nonneg_left h (sq_nonneg α)]
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg z)]

theorem Light.row_more (p : Light n z) (a₀ : Lift z α t) (h : 1 ≤ H)
    (g : A ≤ 9/8*H) :
    z^2*A+2*α*z*(rowCost α*z^2*H) ≤ rowCost α*z^2*H := by
  have b : 2*α*z*rowCost α ≤ 1 :=
    (mul_le_mul (p.row_low a₀) a₀.rowCost_bounds.2 (rowCost_pos _).le
      (by norm_num : (0:ℝ) ≤ 1/32)).trans (by norm_num)
  have q := zero_le_one.trans h
  have w : A+2*α*z*rowCost α*H ≤ rowCost α*H := by
    linarith only [g,q,mul_le_mul_of_nonneg_right b q,
      mul_le_mul_of_nonneg_right a₀.rowCost_bounds.1 q]
  linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg z)]

theorem Light.point_bound (p : Light n z) (a₀ : Lift z α t) (f : i+ls.length=n)
    (c₀ : occupied ls=r+2) (a b : ℕ) :
    pointMass α t i a b ls ≤ rowCost α*z^2*roof (scaled n z) := by
  induction r generalizing i ls a b with
  | zero =>
    obtain ⟨l,w,ys,hw,e,rfl⟩ := extract c₀
    simp only [List.length_append,List.length_replicate,List.length_cons] at f
    have h := roof_one (scaled_nonneg (by omega : 1 ≤ n) z)
    have u₀ := a₀.ap
    have hz := p.pos
    rw [point_skip]
    exact (a₀.row hw (by positivity) (a₀.point_one e (i+l+1)) a b).trans
      (p.row_two a₀ h (p.cap_strip a₀ (by omega) (by omega) _))
  | succ r ih =>
    obtain ⟨l,w,ys,hw,e,rfl⟩ := extract c₀
    simp only [List.length_append,List.length_replicate,List.length_cons] at f
    have h := roof_one (scaled_nonneg (by omega : 1 ≤ n) z)
    have h₁ := zero_le_one.trans h
    have u₀ := rowCost_pos α
    have d : i+l+1+ys.length=n := by omega
    rw [point_skip]
    exact (a₀.row hw (by positivity) (ih d e) a b).trans
      (p.row_more a₀ h (p.cap_strip a₀ (by omega) d _))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
