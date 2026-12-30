module
public import WordBases.FoldQuartetInitial

/-! Convert a local residual into a signed expansion for the displacement from the limiting weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

abbrev refWt (n r : ℕ) := sample (junction r) n
abbrev err (n r : ℕ) (z : ℝ) := scaled n z+slope r*z-junction r
abbrev totalErr (n r : ℕ) (z : ℝ) := ((n:ℝ)-1)*err n r z+advance r^2

structure Expansion (n r : ℕ) (z u v : ℝ) : Prop where
  hn : 2 ≤ n
  hr : 0 < r
  pos : 0 < z
  low : z ≤ 1/32
  earlier : z < refWt n r
  small : refWt n r ≤ 1/4
  left : 5 ≤ junction r
  right : junction r ≤ 7
  hu : |u| ≤ 4
  hv : |v| ≤ 3
  rough : |err n r z| ≤ 4*z^2
  sharp : |err n r z-(u*z^2+v*z^3)| ≤ 13*z^4

theorem Expansion.ref (h : Expansion n r z u v) :
    0 < refWt n r ∧ ((n:ℝ)-1)*refWt n r^2=junction r :=
  sample_spec (junction_pos h.hr) h.hn

theorem Expansion.le (h : Expansion n r z u v) : scaled n z ≤ 7 :=
  (scaled_mono h.hn h.pos h.earlier).le.trans (h.ref.2.le.trans h.right)

theorem Expansion.dist (h : Expansion n r z u v) : |scaled n z-junction r| ≤ 8*z := by
  have p : scaled n z < junction r := (scaled_mono h.hn h.pos h.earlier).trans_eq h.ref.2
  have t := (abs_le.mp h.rough).1
  unfold err at t
  rw [abs_of_neg (sub_neg.mpr p)]
  linarith only [t,mul_le_mul_of_nonneg_right h.low h.pos.le,
    mul_le_mul_of_nonneg_right (slope_bounds r).2.le h.pos.le,h.pos]

theorem Expansion.aggregate (h : Expansion n r z u v) :
    |totalErr n r z-(junction r*u+advance r^2+(junction r*v-slope r*u)*z)| ≤ 140*z^2 := by
  have p := length_pos h.hn
  have b : |((n:ℝ)-1)*(err n r z-(u*z^2+v*z^3))| ≤ 91*z^2 := by
    rw [abs_mul,abs_of_pos p]
    have t := h.le
    unfold scaled at t
    linarith only [mul_le_mul_of_nonneg_left h.sharp p.le,
      mul_le_mul_of_nonneg_right t (sq_nonneg z)]
  have q : |u*err n r z| ≤ 4*(4*z^2) := by
    rw [abs_mul]
    exact mul_le_mul h.hu h.rough (abs_nonneg _) (by norm_num)
  have a : |v*(scaled n z-junction r)*z| ≤ 3*(8*z)*z := by
    rw [abs_mul,abs_mul,abs_of_pos h.pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h.hv h.dist (abs_nonneg _) (by norm_num)) h.pos.le
  have e : totalErr n r z-(junction r*u+advance r^2+(junction r*v-slope r*u)*z) =
      ((n:ℝ)-1)*(err n r z-(u*z^2+v*z^3))+u*err n r z+v*(scaled n z-junction r)*z := by
    unfold totalErr err scaled
    ring
  rw [e]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add b q)) a).trans (by linarith only [sq_nonneg z]))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
