module
public import WordBases.FoldMixtureAffine
public import WordBases.FoldMixtureSharp

/-! An explicit lower bound for the variation needed to beat the best constant shift. The bound holds for a new rule and new coefficients on every sample. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem group_small (h : 675000001 ≤ M) :
    108*(groupIndex M:ℝ)^2+1 ≤ M := by
  have e := (group_range h).2.1
  unfold cycle at e
  exact_mod_cast e

theorem group_large (h : 675000001 ≤ M) :
    (M:ℝ) ≤ 110*(groupIndex M:ℝ)^2 := by
  obtain ⟨a,_,b⟩ := group_range h
  exact (Nat.cast_le.mpr b.le).trans (cycle_size a)

theorem group_positive (h : 675000001 ≤ M) : 0 < (groupIndex M:ℝ) := by
  have e := (group_range h).1
  exact_mod_cast (by omega : 0 < groupIndex M)

theorem fraction_identity (h : 675000001 ≤ M) (pred : ℕ → ℤ) :
    fraction pred M*sampleSize M=hits pred 675000000 M :=
  div_mul_cancel₀ _ (sample_pos h).ne'

theorem cost_inequality (h : 1350000000 ≤ M) (p : 0 ≤ u)
    (g : 40/93+u ≤ fraction pred M)
    (b : hits pred 675000000 M ≤ sampleSize M*(40/93)+x*(groupIndex M:ℝ)) :
    54*u*(groupIndex M:ℝ) ≤ x := by
  have h' : 675000001 ≤ M := by omega
  have d := mul_le_mul_of_nonneg_right g (sample_pos h').le
  rw [fraction_identity h'] at d
  have a : 54*(groupIndex M:ℝ)^2 ≤ sampleSize M :=
    by linarith only [group_small h',sample_twice h]
  apply le_of_mul_le_mul_right _ (group_positive h')
  linarith only [d,b,mul_le_mul_of_nonneg_left a p]

theorem excess_cost (h : 1350000000 ≤ M) (q : Near dft pred) (p : 0 ≤ u)
    (g : 40/93+u ≤ fraction pred M) :
    54*u*(groupIndex M:ℝ) ≤ 600+95*variation dft M :=
  cost_inequality h p g (moving_upper (by omega) (calibrated q))

theorem variation_necessary (h : 1350000000 ≤ M) (q : Near dft pred)
    (p : 0 ≤ u) (g : 40/93+u ≤ fraction pred M) (a : 24 ≤ u*(groupIndex M:ℝ)) :
    u^2*(M:ℝ) ≤ 1760*variation dft M^2 := by
  have r : u*(groupIndex M:ℝ) ≤ 4*variation dft M :=
    by linarith only [a,excess_cost h q p g]
  have t := pow_le_pow_left₀ (by positivity) r 2
  linarith only [t,mul_le_mul_of_nonneg_left (group_large (by omega : 675000001 ≤ M))
    (sq_nonneg u)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
