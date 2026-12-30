module
public import WordBases.FoldEndsSlices

/-! Bound a single row by the restricted volume and the two possible one-sided exits. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem empty_volume (z : ℝ) (i : ℕ) (D : Finset State) :
    volume z i [] D ≤ 1 := by
  have h : #{p ∈ D | p.1=i ∧ p.2=i} ≤ 1 := by
    refine card_le_one.mpr (fun p hp q hq => ?_)
    rw [mem_filter] at hp hq
    exact Prod.ext (hp.2.1.trans hq.2.1.symm) (hp.2.2.trans hq.2.2.symm)
  simp only [volume,flow_nil,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h

theorem row_step (hz : 0 < z) (hw : 0 < w) (hx : 0 ≤ x)
    (d : ∀ a b, flow z (i+1) a b v ≤ x) (a b : ℕ) :
    flow z i a b (w::v) ≤ z^2 * volume z (i+1) v (cut (a+b+w) i) + 2*z*x := by
  rw [flow_transfer z _ _ _ _ hw]
  simp only [move,add_mul,sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [volume,cut,sum_filter,mul_sum]
    refine sum_le_sum (fun p _ => ?_)
    have l := flow_nn hz.le (i+1) p.1 p.2 v
    by_cases h : ready i (a,b) ∧ past i p
    · rw [ite_eq_left h,ite_eq_left h.2]
    rw [ite_eq_right h,zero_mul]
    exact mul_nonneg (sq_nonneg z) (ite_nonneg l le_rfl)
  simp only [ite_mul,zero_mul,← sum_filter]
  have t : #{p ∈ antidiagonal (a+b+w) | edge i (a,b) p} ≤ 2 := by
    refine (singles_out ..).trans ?_
    split <;> decide
  calc
    _ ≤ ∑ _p ∈ antidiagonal (a+b+w) with edge i (a,b) _p, z*x :=
      sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (d p.1 p.2) hz.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_assoc 2]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast t) (mul_nonneg hz.le hx)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
