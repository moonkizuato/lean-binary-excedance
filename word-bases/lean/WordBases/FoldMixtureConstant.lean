module
public import WordBases.FoldMixtureHarmonic

/-! Nested real intervals give one constant valid at every scale. No logarithms, infinite sums or numerical estimates of this constant are assumed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem drift_order (p : 67500 ≤ i) (q : 67500 ≤ j) :
    drift i-16/(i:ℝ) ≤ drift j+16/(j:ℝ) := by
  rcases le_total i j with h|h
  · linarith only [(abs_le.mp (drift_tail p h)).1,show (0:ℝ) ≤ 16/j by positivity]
  linarith only [(abs_le.mp (drift_tail q h)).2,show (0:ℝ) ≤ 16/i by positivity]

def lowerEnds : Set ℝ :=
  {x | ∃ i : ℕ, 67500 ≤ i ∧ x=drift i-16/(i:ℝ)}

def remainderConstant : ℝ := -sSup lowerEnds

theorem drift_constant (h : 67500 ≤ m) :
    |drift m+remainderConstant| ≤ 16/(m:ℝ) := by
  have b : ∀ j ∈ lowerEnds, j ≤ drift m+16/(m:ℝ) := by
    rintro _ ⟨i,a,rfl⟩
    exact drift_order a h
  have a : drift m-16/(m:ℝ) ∈ lowerEnds := ⟨m,h,rfl⟩
  have u := le_csSup (show BddAbove lowerEnds from ⟨_,b⟩) a
  have v := csSup_le ⟨_,a⟩ b
  rw [remainderConstant,abs_le]
  constructor <;> linarith only [u,v]

theorem initial_drift : drift 67500=0 := by
  rw [drift,paid,harmonicTail,residue3 (by decide : 67500 ≤ 67500)]
  norm_num [subtotal]

theorem small_constant : |remainderConstant| ≤ 16/67500 := by
  have h := drift_constant (by decide : 67500 ≤ 67500)
  rwa [initial_drift,zero_add,Nat.cast_ofNat] at h

theorem small_drift (h : 67500 ≤ m) : |drift m| ≤ 16/67500-16/(m:ℝ) := by
  have a := drift_tail (by decide : 67500 ≤ 67500) h
  rwa [initial_drift,sub_zero,Nat.cast_ofNat] at a

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
