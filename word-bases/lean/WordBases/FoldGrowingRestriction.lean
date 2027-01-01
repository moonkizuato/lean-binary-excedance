module
public import WordBases.FoldGrowingAllowance

/-! After a one-row move both endpoints still lie beyond the old cut. This retains the remaining distance in the error terms. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem keep_cut (hj : j ≤ i) {p q₀ : State} (a : past j p) (b : edge i p q₀) :
    past j q₀ := by
  unfold past at a ⊢
  rcases b with ⟨e,_,f⟩|⟨e,_,f⟩ <;> omega

theorem kept_sum (hj : j ≤ i) (s m : ℕ) {F : State → ℝ}
    (nn : ∀ q₀, 0 ≤ F q₀) :
    ∑ p ∈ SparseEnds.cut s j, ∑ q₀ ∈ antidiagonal m, oneRow i p q₀ * F q₀ ≤
      2 * ∑ q₀ ∈ SparseEnds.cut m j, F q₀ := by
  rw [sum_comm]
  conv_rhs => rw [SparseEnds.cut,sum_filter,mul_sum]
  refine sum_le_sum (fun q₀ _ => ?_)
  by_cases h : past j q₀
  · rw [ite_eq_left h,← sum_mul]
    exact mul_le_mul_of_nonneg_right (in_two (filter_subset ..) _ _) (nn _)
  rw [ite_eq_right h,mul_zero]
  refine le_of_eq (sum_eq_zero (fun p hp => ?_))
  have f : ¬edge i p q₀ := fun e => h (keep_cut hj (mem_filter.mp hp).2 e)
  simp [oneRow,f]

theorem kept_residual (ht : 0 < t) (hj : j ≤ i) (s m : ℕ) (ls : List ℕ) :
    ∑ p ∈ SparseEnds.cut s j, residual t i m ls p ≤ 2 * band t (i+1) j m ls :=
  kept_sum hj s m (fun _ => flow_nn ht.le ..)

theorem one_bound (ht : 0 < t) (hw : 0 < w) (hj : j ≤ i) (s : ℕ) (ls : List ℕ) :
    band t i j s (w::ls) ≤
      slots t s j i * band t (i+1) i (s+w) ls + 2*t*band t (i+1) j (s+w) ls := by
  rw [band_split t hw,slots]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (kept_residual ht hj s (s+w) ls)
    ht.le).trans_eq (by ring))

theorem kept_pair (ht : 0 < t) (hb : 0 < b) (hj : j < i) (e : i+1+l=k)
    (p : 0 < #(core s j i)) (q₁ : 0 < #(core m i k)) (ls : List ℕ) :
    ∑ u₀ ∈ SparseEnds.cut s j, residual t i m (List.replicate l 0 ++ b::ls) u₀ ≤
      4*((loss s j i:ℝ)+loss m i k) * (t^2*band t (k+1) k (m+b) ls) +
      4*t*band t (k+1) j (m+b) ls := by
  simp only [adjacent t hb e m ls,sum_add_distrib,← sum_mul,← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right (edge_cost p q₁)
    (mul_nonneg (sq_nonneg t) (band_nn ht ..))) ?_
  have a := kept_sum hj.le s m (F:=residual t k (m+b) ls) (fun _ => residual_nn ht ..)
  have g := kept_residual ht (by omega : j ≤ k) m (m+b) ls
  exact (mul_le_mul_of_nonneg_left (a.trans
    (mul_le_mul_of_nonneg_left g (by norm_num))) ht.le).trans_eq (by ring)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
