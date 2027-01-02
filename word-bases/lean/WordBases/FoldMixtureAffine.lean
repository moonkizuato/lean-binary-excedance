module
public import WordBases.FoldMixtureSegments

/-! Every affine function of the square-root coordinate gives a monotone correction to the leading term. The estimate is uniform over both coefficients. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem one_way_upper (h : 675000001 ≤ M) (a : OneWay dft 675000001 M)
    (q : Near dft pred) :
    hits pred 675000000 M ≤ sampleSize M*(40/93)+1075*(groupIndex M:ℝ) := by
  have e := pieces_upper (.step .start h a) q
  norm_num at e ⊢
  exact e

theorem sqrt_coordinate_mono (p : 2 ≤ i) (q : i ≤ j) :
    forecast i 2 ≤ forecast j 2 := by
  have h : (level i:ℝ) ≤ level j := Nat.cast_le.mpr (by unfold level;omega)
  rw [prediction_level p,prediction_level (p.trans q)] at h
  by_contra! a
  linarith only [h,pow_lt_pow_left₀ a (forecast_pos (p.trans q) (by decide : 0 < 2)).le
    (by decide : 2 ≠ 0)]

def adjust (a b : ℝ) (n : ℕ) : ℝ := (a-62/27)*forecast n 2+(b+155000)

theorem adjust_eq (a b : ℝ) (n : ℕ) :
    trend n+adjust a b n=a*forecast n 2+b := by
  unfold trend adjust
  ring

theorem adjust_one_way (a b : ℝ) (M : ℕ) : OneWay (adjust a b) 675000001 M := by
  rcases le_total 0 (a-62/27) with h|h
  · left
    exact fun n p _ => add_le_add_left
      (mul_le_mul_of_nonneg_left (sqrt_coordinate_mono (by omega : 2 ≤ n) (Nat.le_succ _)) h) _
  right
  exact fun n p _ => add_le_add_left
    (mul_le_mul_of_nonpos_left (sqrt_coordinate_mono (by omega : 2 ≤ n) (Nat.le_succ _)) h) _

theorem affine_upper (h : 675000001 ≤ M)
    (q : ∀ n : ℕ, 675000001 ≤ n → |(pred n:ℝ)-(a*forecast n 2+b)| ≤ 1/2) :
    hits pred 675000000 M ≤ sampleSize M*(40/93)+1075*(groupIndex M:ℝ) := by
  apply one_way_upper h (adjust_one_way a b M)
  intro n e
  rw [adjust_eq]
  exact q n e

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
