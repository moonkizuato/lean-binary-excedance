module
public import WordBases.FoldShiftedSplit

/-! Two adjacent one-row choices cost two powers of the small parameter. One such choice followed by a double step is bounded by the two defects. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem adjacent (z : ℝ) (hb : 0 < b) (e : i+1+l=k) (t : ℕ)
    (ls : List ℕ) (p : State) :
    residual z i t (List.replicate l 0 ++ b::ls) p =
      (∑ q ∈ valid t k, oneRow i p q) * (z^2*band z (k+1) k (t+b) ls) +
      z * ∑ q ∈ antidiagonal t, oneRow i p q * residual z k (t+b) ls q := by
  rw [residual,valid,sum_filter,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun q hq => ?_)
  rw [zeros,e,split_flow z hb hq]
  split_ifs <;> ring

theorem residual_pair (hz : 0 < z) (hb : 0 < b) (e : i+1+l=k)
    (p : 0 < #(core s j i)) (r : 0 < #(core t i k))
    (f : band z (k+1) k (t+b) ls ≤ C)
    (g : SparseEnds.volume z (k+1) ls (antidiagonal (t+b)) ≤ C) :
    ∑ u ∈ SparseEnds.cut s j, residual z i t (List.replicate l 0 ++ b::ls) u ≤
      (4*((loss s j i:ℝ)+loss t i k)) * (z^2*C) + 4*z*C := by
  have u :
      ∑ u ∈ SparseEnds.cut s j, ∑ q ∈ antidiagonal t,
        oneRow i u q * residual z k (t+b) ls q ≤ 2*(2*C) := by
    rw [sum_comm]
    have a := residual_sum hz (s:=t) (by rfl : antidiagonal t ⊆ antidiagonal t) k (t+b) ls
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (a.trans (mul_le_mul_of_nonneg_left g (by norm_num))) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum (fun q _ => ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (in_two (filter_subset ..) i q) (residual_nn hz ..)
  simp only [adjacent z hb e t ls,sum_add_distrib,← sum_mul,← mul_sum]
  refine add_le_add ?_ ?_
  · exact mul_le_mul (edge_cost p r) (mul_le_mul_of_nonneg_left f (sq_nonneg z))
      (mul_nonneg (sq_nonneg _) (band_nn hz ..)) (by positivity)
  exact (mul_le_mul_of_nonneg_left u hz.le).trans_eq (by ring)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
