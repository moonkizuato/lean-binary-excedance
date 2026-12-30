module
public import WordBases.FoldShiftedEdges

/-! Separate double steps exactly from one-row steps at a prescribed positive digit. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def band (z : ℝ) (i j s : ℕ) (ls : List ℕ) :=
  SparseEnds.volume z i ls (SparseEnds.cut s j)

def residual (z : ℝ) (i t : ℕ) (ls : List ℕ) (p : State) :=
  ∑ q ∈ antidiagonal t, oneRow i p q * flow z (i+1) q.1 q.2 ls

theorem band_nn (hz : 0 < z) (i j s : ℕ) (ls : List ℕ) :
    0 ≤ band z i j s ls := by
  unfold band SparseEnds.volume
  exact sum_nonneg (fun _ _ => flow_nn hz.le ..)

theorem residual_nn (hz : 0 < z) (i t : ℕ) (ls : List ℕ) (p : State) :
    0 ≤ residual z i t ls p :=
  sum_nonneg (fun _ _ => mul_nonneg (oneRow_nn ..) (flow_nn hz.le ..))

theorem split_flow (z : ℝ) (hw : 0 < w) {p : State} (a : p ∈ antidiagonal s)
    (i : ℕ) (ls : List ℕ) :
    flow z i p.1 p.2 (w::ls) =
      (if ready i p then z^2 * band z (i+1) i (s+w) ls else 0) +
        z * residual z i (s+w) ls p := by
  rw [flow_transfer z _ _ _ _ hw,mem_antidiagonal.mp a]
  simp only [move,add_mul,sum_add_distrib,Prod.mk.eta]
  congr 1
  · by_cases e : ready i p
    · rw [ite_eq_left e,band,SparseEnds.volume,SparseEnds.cut,sum_filter,mul_sum]
      refine sum_congr rfl (fun q _ => ?_)
      rw [ite_mul,zero_mul]
      split_ifs <;> first | rfl | exact (mul_zero _).symm | tauto
    simp [e]
  rw [residual,mul_sum]
  refine sum_congr rfl (fun q _ => ?_)
  by_cases e : edge i p q <;> simp [oneRow,e]

theorem residual_sum (hz : 0 < z) {D : Finset State} (sub : D ⊆ antidiagonal s)
    (i t : ℕ) (ls : List ℕ) :
    ∑ p ∈ D, residual z i t ls p ≤ 2 * SparseEnds.volume z (i+1) ls (antidiagonal t) := by
  unfold residual
  rw [sum_comm,SparseEnds.volume,mul_sum]
  refine sum_le_sum (fun q _ => ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (in_two sub i q) (flow_nn hz.le ..)

theorem band_split (z : ℝ) (hw : 0 < w) (i j s : ℕ) (ls : List ℕ) :
    band z i j s (w::ls) =
      (#(core s j i):ℝ)*z^2 * band z (i+1) i (s+w) ls +
      z * ∑ p ∈ SparseEnds.cut s j, residual z i (s+w) ls p := by
  have h (p : State) (a : p ∈ SparseEnds.cut s j) :=
    split_flow z hw (mem_filter.mp a).1 i ls
  rw [band,SparseEnds.volume,sum_congr rfl h,sum_add_distrib,← sum_filter,
    sum_const,nsmul_eq_mul,← mul_assoc,← mul_sum]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
