module
public import WordBases.FoldMixtureAnytime

/-! The least total variation divided by the square-root coordinate tends to seventy over twenty-seven. An explicit harmonic tail estimate gives the quantified limit. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem harmonic_le (a : 67500 ≤ k) (b : k ≤ m) :
    harmonicTail m ≤ harmonicTail k+(m:ℝ)/k := by
  have p : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  induction m, b using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (by positivity)
  | succ j h ih =>
    rw [harmonic_next (a.trans h),Nat.cast_succ,add_div]
    have u := one_div_le_one_div_of_le p (Nat.cast_le.mpr h)
    linarith only [ih,u]

theorem slope_bound (h : 675000001 ≤ M) (a : 67500 ≤ k) (b : k ≤ tick M 2) :
    |variation follow M-70/27*forecast M 2| ≤
      (175004+36*harmonicTail k)+36*forecast M 2/k := by
  have p := harmonic_le a b
  have t := harmonic_nonneg (tick M 2)
  have r := harmonic_nonneg k
  have l := div_le_div_of_nonneg_right (prediction_cell h rfl).1 (Nat.cast_nonneg (α:=ℝ) k)
  have d : (0:ℝ) ≤ (tick M 2:ℝ)/k := by positivity
  have q := abs_lt.mp (anytime_approximation h)
  rw [abs_le,mul_div_assoc]
  constructor <;> linarith only [p,t,r,l,d,q]

theorem cost_limit (hu : 0 < u) :
    ∃ B : ℕ, ∀ M : ℕ, B ≤ M → 675000001 ≤ M ∧
      |variation follow M/forecast M 2-70/27| < u := by
  obtain ⟨j,a⟩ := exists_nat_gt (72/u)
  obtain ⟨k,t,wk⟩ : ∃ k : ℕ, 67500 ≤ k ∧ j ≤ k := ⟨max 67500 j,le_max_left ..,le_max_right ..⟩
  have w : 72 < (k:ℝ)*u := (div_lt_iff₀ hu).mp
    (a.trans_le (Nat.cast_le.mpr wk))
  obtain ⟨i,b⟩ := exists_nat_gt (2*(175004+36*harmonicTail k)/u)
  refine ⟨beginCell (i+k)+1,fun M h => ?_⟩
  have g := begin_bound (t.trans (Nat.le_add_left k i))
  have e : 675000001 ≤ M := by omega
  have l := (begin_lt (by omega : 2 ≤ M)).mp (show beginCell (i+k) < M from h)
  have s : k ≤ tick M 2 := by
    have v := (prediction_cell e rfl).2
    have r : (i:ℝ)+k < (tick M 2:ℝ)+1 := by rw [← Nat.cast_add];exact l.trans v
    have d : i+k < tick M 2+1 := by exact_mod_cast r
    omega
  have d := (div_lt_iff₀ hu).mp
    (b.trans ((Nat.cast_le.mpr (Nat.le_add_right i k)).trans_lt l))
  have pos := forecast_pos (by omega : 2 ≤ M) (by decide : 0 < 2)
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have r : 36*forecast M 2/k < u*forecast M 2/2 := by
    rw [div_lt_iff₀ kp]
    linarith only [mul_lt_mul_of_pos_right w pos]
  refine ⟨e,?_⟩
  rw [show variation follow M/forecast M 2-70/27=(variation follow M-70/27*forecast M 2)/forecast M 2 by
    rw [sub_div,mul_div_cancel_right₀ _ pos.ne'],abs_div,abs_of_pos pos,div_lt_iff₀ pos]
  linarith only [slope_bound e t s,d,r]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
