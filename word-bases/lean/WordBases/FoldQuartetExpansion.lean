module
public import WordBases.FoldQuartetReference

/-! Uniform control of the remainder in the two-term expansion of the displacement. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem Expansion.conclusion (h : Expansion n r z u v)
    (f : junction r*u+advance r^2=2*junction r*x)
    (g : junction r*v-slope r*u=2*junction r*y)
    (c : |junction r*v-slope r*u| ≤ 30) :
    |offset n r z-(x*refWt n r+y*refWt n r^2)| ≤ 20*refWt n r^3 := by
  let t := refWt n r
  let a := junction r*u+advance r^2
  let b := junction r*v-slope r*u
  have p : 0 < t := h.ref.1
  have d : |t*(totalErr n r z-(a+b*z))| ≤ 140*t^3 := by
    rw [abs_mul,abs_of_pos p]
    have e : |totalErr n r z-(a+b*z)| ≤ 140*t^2 :=
      h.aggregate.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.pos.le h.earlier.le 2)
        (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left e p.le]
  have l : |t*(b*(z-t))| ≤ 30*t^3 := by
    rw [abs_mul,abs_mul,abs_of_pos p]
    have e : |b| *|z-t| ≤ 30*t^2 := mul_le_mul c h.close (abs_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left e p.le]
  have j : 0 ≤ t*offset n r z^2 := mul_nonneg p.le (sq_nonneg _)
  have k : t*offset n r z^2 ≤ 16*t^3 := by
    have m := pow_le_pow_left₀ (abs_nonneg _) h.short 2
    rw [sq_abs] at m
    change _ ≤ (4*t)^2 at m
    linarith only [mul_le_mul_of_nonneg_left m p.le]
  have m : 2*junction r*(offset n r z-(x*t+y*t^2)) =
      t*(totalErr n r z-(a+b*z))+t*(b*(z-t))-t*offset n r z^2 := by
    change a=_ at f
    change b=_ at g
    have r₀ := h.id
    change 2*junction r*offset n r z = t*totalErr n r z-t*offset n r z^2 at r₀
    rw [f,g]
    linarith only [r₀]
  apply le_of_mul_le_mul_left _ (show 0 < 2*junction r by linarith only [h.left])
  rw [← abs_of_pos (show 0 < 2*junction r by linarith only [h.left]),← abs_mul,m,
    abs_of_pos (show 0 < 2*junction r by linarith only [h.left])]
  change _ ≤ 2*junction r*(20*t^3)
  have a₀ := abs_le.mp d
  have b₀ := abs_le.mp l
  exact abs_le.mpr (by constructor <;> linarith only [a₀,b₀,k,j,
    mul_le_mul_of_nonneg_right h.left (pow_nonneg p.le 3),pow_pos p 3])

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
