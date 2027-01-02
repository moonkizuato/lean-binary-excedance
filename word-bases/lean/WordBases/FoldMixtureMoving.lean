module
public import WordBases.FoldMixtureLocal

/-! Arbitrary varying corrections, including those chosen after seeing a whole finite sample. Only the sum of their absolute changes enters the estimate. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem complete_variation (c : Calibrated dft pred) (h : 2500 ≤ j) (q : j ≤ k) :
    |deviation dft pred 675000000 (cycle j)| ≤ 1+378*((j:ℝ)-2500)+
      95*(k:ℝ)*variation dft (cycle j) := by
  induction j, h using Nat.le_induction with
  | base =>
    have a := deviation_size dft pred (show 675000000 ≤ cycle 2500 by decide)
    have b : (cycle 2500:ℝ)=675000001 := by norm_num [cycle]
    have u := mul_nonneg (show 0 ≤ 95*(k:ℝ) by positivity) (var_nonneg dft (cycle 2500))
    rw [Nat.cast_ofNat] at a
    push_cast
    linarith only [a,b,u]
  | succ j h ih =>
    have v := cycle_first h
    have e : j ≤ k := by omega
    rw [deviation_add _ _ (show 675000000 ≤ cycle j by omega) (cycle_mono (Nat.le_succ _)),
      Nat.cast_succ]
    exact (abs_add_le ..).trans (by linarith only [ih e,cycle_variation h e c])

theorem moving_estimate (h : 675000001 ≤ M) (c : Calibrated dft pred) :
    |deviation dft pred 675000000 M| ≤ (600+95*variation dft M)*(groupIndex M:ℝ) := by
  obtain ⟨p,q,r⟩ := group_range h
  have a := cycle_first p
  have v := var_le dft a q
  rw [cycle_gap] at r
  have e : (M:ℝ) ≤ cycle (groupIndex M)+216*(groupIndex M:ℝ)+108 := by exact_mod_cast r.le
  have u := complete_variation c p le_rfl
  rw [deviation_add _ _ (show 675000000 ≤ cycle (groupIndex M) by omega) q]
  refine (abs_add_le ..).trans ?_
  have w : (2500:ℝ) ≤ groupIndex M := by exact_mod_cast p
  linarith only [e,u,deviation_size dft pred q,w,
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) (groupIndex M))]

theorem moving_upper (h : 675000001 ≤ M) (c : Calibrated dft pred) :
    hits pred 675000000 M ≤ sampleSize M*(40/93) +
      (600+95*variation dft M)*(groupIndex M:ℝ) := by
  have a := (expect_range dft (by omega : 675000000 ≤ M)).2
  have b := (abs_le.mp (moving_estimate h c)).2
  rw [Nat.cast_ofNat] at a
  unfold deviation at b
  unfold sampleSize
  linarith only [a,b]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
