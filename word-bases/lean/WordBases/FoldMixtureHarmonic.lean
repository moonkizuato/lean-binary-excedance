module
public import WordBases.FoldMixtureToll

/-! Separate the harmonic drift from the accumulated short-block costs. A residual divided by the index makes the remaining differences absolutely summable. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def harmonicTail (m : ℕ) : ℝ := ∑ i ∈ Ico 67500 m, 1/(i:ℝ)

def drift (m : ℕ) : ℝ :=
  paid m-(961/27)*harmonicTail m-(31/54)*residual3 m/m

theorem harmonic_next (h : 67500 ≤ m) :
    harmonicTail (m+1)=harmonicTail m+1/(m:ℝ) := sum_Ico_succ_top h _

theorem residual_step (h : 67500 ≤ m) :
    residual3 (m+1)-residual3 m=27*(runLength m:ℝ)-62 := by
  rw [residual3,residual3,full_next h,Nat.cast_add,Nat.cast_succ]
  ring

theorem drift_next (h : 67500 ≤ m) :
    drift (m+1)-drift m=toll m-(31/2)*(runLength m:ℝ)/m+
      (31/54)*residual3 (m+1)*(1/(m:ℝ)-1/((m:ℝ)+1)) := by
  have v : residual3 m=residual3 (m+1)-27*(runLength m:ℝ)+62 :=
    by linarith only [residual_step h]
  rw [drift,drift,paid_next h,harmonic_next h,Nat.cast_succ,v]
  ring

theorem scaled_residue (h : 67500 ≤ m) : |31/54*residual3 m| ≤ 15 := by
  rw [abs_le]
  constructor <;> linarith only [residual_bounds h]

theorem drift_increment (h : 67500 ≤ m) :
    |drift (m+1)-drift m| ≤ 16/(m:ℝ)-16/((m:ℝ)+1) := by
  have q := toll_error h
  have a := (abs_nonneg _).trans q
  have e := mul_le_mul_of_nonneg_right (scaled_residue (by omega : 67500 ≤ m+1)) a
  rw [drift_next h]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg a]
  simp only [div_eq_mul_inv] at q e ⊢
  linarith only [q,e]

theorem drift_tail (h : 67500 ≤ m) (p : m ≤ j) :
    |drift j-drift m| ≤ 16/(m:ℝ)-16/(j:ℝ) := by
  induction j, p using Nat.le_induction with
  | base => simp
  | succ i a ih =>
    rw [Nat.cast_succ,← sub_add_sub_cancel (drift (i+1)) (drift i) (drift m)]
    exact (abs_add_le ..).trans (by linarith only [ih,drift_increment (h.trans a)])

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
