module
public import WordBases.FoldGrowingCubic

/-! An absolute error bound for the weight itself, with a coefficient only linear in the rank. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem scaled_gap (hn : 2 ≤ n) (hz : 0 < z) (hy : 0 < y) :
    ((n:ℝ)-1)*|z-y| * (z+y) = |scaled n z-scaled n y| := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [scaled,scaled,← mul_sub,sq_sub_sq,abs_mul,abs_mul,
    abs_of_nonneg (by linarith only [a] : 0 ≤ (n:ℝ)-1),
    abs_of_pos (add_pos hz hy)]
  ring

theorem cubic_rate (hr : 0 < r) (e : size r ≤ n) :
    ((n:ℝ)-1)*|threshold n r-sample (junction r) n| < 51*((r:ℝ)+2) := by
  obtain ⟨s₀,_,a,_⟩ := cubic_switch hr e
  have hn := size_two e
  obtain ⟨p,h⟩ := sample_spec (junction_pos hr) hn
  apply lt_of_mul_lt_mul_right _ (add_pos s₀.pos p).le
  rw [scaled_gap hn s₀.pos p,h]
  exact a.trans_lt (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ p) (by positivity))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
