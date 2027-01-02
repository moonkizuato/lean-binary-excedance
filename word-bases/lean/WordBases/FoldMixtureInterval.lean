module
public import WordBases.FoldMixtureHits

/-! Transfer a uniform strict-threshold estimate to closed upper and open lower tests. This step keeps the same bounds for either choice at a rounding tie. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem close_gap (u₀ : 0 ≤ u) (h : ∀ t : ℝ, 0 < t → x ≤ y+u*t) : x ≤ y := by
  by_contra! a
  have d : 0 < u+1 := by linarith only [u₀]
  let t := (x-y)/(u+1)
  have p : 0 < t := div_pos (sub_pos.mpr a) d
  have e : t*(u+1)=x-y := div_mul_cancel₀ _ d.ne'
  linarith only [h t p,e,p]

theorem right_control (h : 0 ≤ u) (x : ℝ) (v : 0 < t) :
    u*law (x+t) ≤ u*law x+u*t := by
  have a : law (x+t) ≤ law x+t := by
    linarith only [law_dist (by linarith only [v] : x ≤ x+t),v]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left a h

theorem hits_upper (h : i ≤ j) (g : ∀ x : ℝ, |err i j x| ≤ R) (A : a ≤ b)
    (p : ∀ n : ℕ, i < n → n ≤ j → pred n = count3 n → a ≤ discrepancy n ∧ discrepancy n ≤ b) :
    hits pred i j ≤ ((j:ℝ)-i)*(law b-law a)+2*R := by
  have u : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr h)
  refine close_gap u (fun t ht => ?_)
  have l := (abs_le.mp (g a)).1
  have r := (abs_le.mp (g (b+t))).2
  unfold err at l r
  linarith only [upper_test A p ht,right_control u b ht,l,r]

theorem hits_lower (h : i ≤ j) (g : ∀ x : ℝ, |err i j x| ≤ R)
    (p : ∀ n : ℕ, i < n → n ≤ j → a < discrepancy n → discrepancy n < b → pred n = count3 n) :
    ((j:ℝ)-i)*(law b-law a)-2*R ≤ hits pred i j := by
  have u : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr h)
  refine close_gap u (fun t ht => ?_)
  have l := (abs_le.mp (g b)).1
  have r := (abs_le.mp (g (a+t))).2
  unfold err at l r
  linarith only [lower_test p ht,right_control u a ht,l,r]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
