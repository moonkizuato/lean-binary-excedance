module
public import WordBases.FoldMixtureExpansion

/-! A harmonic approximation at every stopping length and a finite square-root bound for the least cost of perfect fitting. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem harmonic_nonneg (m : ℕ) : 0 ≤ harmonicTail m :=
  sum_nonneg fun _ _ => by positivity

theorem completed_margin (h : 67500 ≤ m) :
    |variation follow (beginCell m) -
      (70/27*((m:ℝ)-67500)-(961/27)*harmonicTail m)| < 1 := by
  have a := abs_lt.mp (approximation_bound h)
  unfold approximation at a
  rw [abs_lt]
  constructor <;> linarith only [a,residual_bounds h]

theorem anytime_approximation (h : 675000001 ≤ M) :
    |variation follow M -
      (70/27*(forecast M 2-67500)-(961/27)*harmonicTail (tick M 2))| < 4 := by
  obtain ⟨a,b,c⟩ := covering_cell h
  obtain ⟨l,r⟩ := prediction_cell h rfl
  have u := abs_lt.mp (completed_margin a)
  have v := abs_lt.mp (completed_margin (by omega : 67500 ≤ tick M 2+1))
  rw [Nat.cast_succ,harmonic_next a] at v
  have t : 0 ≤ 1/(tick M 2:ℝ) := by positivity
  rw [abs_lt]
  constructor <;> linarith only [l,r,u,v,t,var_le follow (begin_bound a) b,var_le follow h c]

theorem tracking_upper (h : 675000001 ≤ M) :
    27*variation follow M^2 < 1225*((M:ℝ)-1) := by
  have a := (abs_lt.mp (anytime_approximation h)).2
  have t : variation follow M < 70/27*forecast M 2 :=
    by linarith only [a,harmonic_nonneg (tick M 2)]
  have v := pow_lt_pow_left₀ t (var_nonneg _ _) (by decide : 2 ≠ 0)
  have q := prediction_level (by omega : 2 ≤ M)
  rw [cast_level (by omega)] at q
  linarith only [v,q]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
