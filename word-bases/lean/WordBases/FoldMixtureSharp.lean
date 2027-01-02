module
public import WordBases.FoldMixtureStretch

/-! The square-root count error is necessary even at a fixed threshold. The witnesses occur in every complete cycle. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

theorem large_error (h : 2500 ≤ j) :
    ∃ M : ℕ, cycle j ≤ M ∧ M ≤ cycle (j+1) ∧
      4/3*(j:ℝ) < |err 675000000 M 18| := by
  have p : 67500 ≤ 27*j+17 := by omega
  have q : cycle j ≤ endBlock (27*j+17) := by
    have a := cells_mono (show 27*j ≤ 27*j+17 by omega)
    rw [cycle_start] at a
    have c := lengths_23 (27*j+17)
    unfold runLength at c
    omega
  have r := (block_end p).le
  have u : beginCell (27*j+17+1) ≤ cycle (j+1) := by
    rw [← cycle_start]
    exact cells_mono (by omega)
  rcases lt_or_ge (4/3*(j:ℝ)) |err 675000000 (endBlock (27*j+17)) 18| with a|a
  · exact ⟨_,q,r.trans u,a⟩
  exact ⟨_,q.trans r,u,(lt_abs.mpr (Or.inr (by linarith only [(abs_le.mp a).2,stretch h])))⟩

theorem cycle_size (h : 2500 ≤ j) : (cycle (j+1):ℝ) ≤ 110*(j:ℝ)^2 := by
  have t : (2500:ℝ) ≤ j := by exact_mod_cast h
  unfold cycle
  push_cast
  linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) j),t]

theorem sharp_error (h : 2500 ≤ j) :
    ∃ M : ℕ, cycle j ≤ M ∧ M ≤ cycle (j+1) ∧
      (M:ℝ) < 64*(tally 675000000 M 18-sampleSize M*law 18)^2 := by
  obtain ⟨M,l,u,g⟩ := large_error h
  have a := pow_lt_pow_left₀ g (by positivity) (by decide : 2 ≠ 0)
  rw [sq_abs,err,Nat.cast_ofNat] at a
  have b := (Nat.cast_le (α:=ℝ) |>.mpr u).trans (cycle_size h)
  refine ⟨M,l,u,?_⟩
  unfold sampleSize
  linarith only [a,b,sq_nonneg (j:ℝ)]

theorem sharp_cdf (B : ℕ) :
    ∃ M : ℕ, B ≤ M ∧ 675000001 ≤ M ∧ 1 < 64*(M:ℝ)*(cdf M 18-law 18)^2 := by
  let j := B+2500
  have h : 2500 ≤ j := by unfold j;omega
  obtain ⟨M,l,_,q⟩ := sharp_error h
  have g : 675000001 ≤ M := (show 675000001 ≤ cycle 2500 by decide).trans ((cycle_mono h).trans l)
  have w : B ≤ M := by
    have a := Nat.mul_le_mul_right j (show 1 ≤ j by omega)
    rw [one_mul] at a
    unfold cycle at l
    rw [sq] at l
    unfold j at *
    omega
  refine ⟨M,w,g,?_⟩
  have v := cdf_identity g 18
  rw [err,Nat.cast_ofNat] at v
  change (cdf M 18-law 18)*sampleSize M = tally 675000000 M 18-sampleSize M*law 18 at v
  rw [← v,mul_pow] at q
  have b : sampleSize M ≤ (M:ℝ) := by unfold sampleSize;linarith
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sample_pos g).le b 2)
    (sq_nonneg (cdf M 18-law 18))
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) M)
  linarith only [q,a]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
