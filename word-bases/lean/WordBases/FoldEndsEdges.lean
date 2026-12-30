module
public import WordBases.FoldEndsTransfer
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Sharper one-sided norms at the first and last positive digits. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem core_le (z : ℝ) (h : k < w) : core k z (z^2) z ≤ z^2*side z w := by
  have g : (k:ℝ)+1 ≤ w := by exact_mod_cast h
  unfold side core
  linarith only [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ z^4)]

theorem row_square (hz : 0 < z) (hw : 0 < w) (i : ℕ) :
    (∑ q ∈ antidiagonal w, (move z i (0,0) q)^2) ≤ z^2 * side z w := by
  have hp : (0,0) ∈ antidiagonal (0:ℕ) := mem_antidiagonal.mpr rfl
  have r : ready i (0,0) := ⟨by simp,by simp⟩
  have h := row_bound hp hz.le (sq_nonneg z) hz.le i w
  rw [ite_eq_left r,zero_add] at h
  refine le_trans ?_ (h.trans (core_le z (by unfold cols;split <;> omega)))
  refine sum_le_sum (fun q _ => ?_)
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (move_nn hz.le ..)
  rw [move]
  by_cases e : edge i (0,0) q
  · have p := (toggle e).mp r
    simp [e,p]
  rw [ite_eq_right e, add_zero]
  by_cases c : past i q
  · rw [ite_eq_left ⟨r,c⟩,ite_eq_left c]
  rw [ite_eq_right (fun g => c g.2),ite_eq_right c]
  exact hz.le

theorem col_square (hz : 0 < z) (hw : 0 < w) (e : s+w=n+n) (g : i < n) :
    (∑ p ∈ antidiagonal s, (move z i p (n,n))^2) ≤ z^2 * side z w := by
  have hq : (n,n) ∈ antidiagonal (s+w) := mem_antidiagonal.mpr e.symm
  have r : past i (n,n) := ⟨g,g⟩
  have h := col_bound hq hz.le (sq_nonneg z) hz.le i
  rw [ite_eq_left r] at h
  refine le_trans ?_ (h.trans (core_le z (by unfold rows;split <;> omega)))
  refine sum_le_sum (fun p _ => ?_)
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (move_nn hz.le ..)
  rw [move]
  by_cases f : edge i p (n,n)
  · have l : ¬ready i p := fun a => (toggle f).mp a r
    simp [f,l]
  rw [ite_eq_right f,add_zero]
  by_cases c : ready i p
  · rw [ite_eq_left ⟨c,r⟩,ite_eq_left c]
  rw [ite_eq_right (fun u => c u.1),ite_eq_right c]
  exact hz.le

theorem first_step (hz : 0 < z) (hw : 0 < w) (i : ℕ) (v : List ℕ) :
    (flow z i 0 0 (w::v))^2 ≤ z^2 * side z w * energy z (i+1) w v := by
  rw [flow_transfer z _ _ _ _ hw,Nat.zero_add]
  refine (Finset.sum_mul_sq_le_sq_mul_sq (antidiagonal w) (move z i (0,0))
    (fun q => flow z (i+1) q.1 q.2 v)).trans ?_
  exact mul_le_mul_of_nonneg_right (row_square hz hw i) (sum_nonneg (fun _ _ => sq_nonneg _))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
