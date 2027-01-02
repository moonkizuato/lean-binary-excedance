module
public import WordBases.FoldMixtureBands

/-! Within any full cycle, the number of correct predictions differs from the sum of the individual probabilities by a constant plus a variation term. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem band_estimate (p : 675000001 ≤ i) (q : i ≤ j) (c : Calibrated dft pred)
    (h : ∀ x : ℝ, |err i j x| ≤ R)
    (g : ∀ n : ℕ, i ≤ n → n ≤ j → a ≤ dft n ∧ dft n ≤ b) :
    |deviation dft pred i j| ≤ 2*R+((j:ℝ)-i)*(27/62*(b-a)) := by
  have e : a ≤ b := (g i le_rfl q).1.trans (g i le_rfl q).2
  have u : left a ≤ right b := by unfold right;linarith only [left_mono e]
  have v := hits_upper (pred:=pred) q h u (by
    intro n l r t
    obtain ⟨s,w⟩ := abs_le.mp ((c n (p.trans l.le)).1 t)
    have m := g n l.le r
    unfold right left
    constructor <;> linarith only [s,w,m])
  have y := hits_lower (pred:=pred) (a:=left b) (b:=right a) q h (by
    intro n l r t f
    apply (c n (p.trans l.le)).2
    have m := g n l.le r
    unfold right left at f
    unfold left at t
    rw [abs_lt]
    constructor <;> linarith only [t,f,m])
  rw [deviation,abs_le]
  constructor <;> linarith only [v,y,inner_sum q g,outer_sum q g]

theorem cycle_first (h : 2500 ≤ j) : 675000001 ≤ cycle j :=
  (show 675000001 ≤ cycle 2500 by decide).trans (cycle_mono h)

theorem cycle_variation (h : 2500 ≤ j) (q : j ≤ k) (c : Calibrated dft pred) :
    |deviation dft pred (cycle j) (cycle (j+1))| ≤
      378+95*(k:ℝ)*(variation dft (cycle (j+1))-variation dft (cycle j)) := by
  have p := cycle_first h
  have e := cycle_mono (Nat.le_succ j)
  obtain ⟨a,b⟩ := var_band dft p e
  have v := sub_nonneg.mpr (var_le dft p e)
  have t : (cycle (j+1):ℝ)-cycle j ≤ 217*(k:ℝ) := by
    rw [cycle_gap]
    push_cast
    linarith only [show (2500:ℝ) ≤ j by exact_mod_cast h,show (j:ℝ) ≤ k by exact_mod_cast q]
  refine (band_estimate p e c (cycle_error h) b).trans ?_
  linarith only [mul_le_mul_of_nonneg_right t v,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) v]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
