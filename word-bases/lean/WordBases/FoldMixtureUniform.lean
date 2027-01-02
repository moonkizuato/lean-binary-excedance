module
public import WordBases.FoldMixturePrefix

/-! Quantitative uniform convergence on all real thresholds. The sample starts at length 675000001 and includes the upper endpoint. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

def cdf (M : ℕ) (x : ℝ) := tally 675000000 M x/sampleSize M

theorem sample_pos (h : 675000001 ≤ M) : 0 < sampleSize M := by
  have p : (675000001:ℝ) ≤ M := by exact_mod_cast h
  unfold sampleSize
  linarith only [p]

theorem sample_twice (h : 1350000000 ≤ M) : (M:ℝ) ≤ 2*sampleSize M := by
  have p : (1350000000:ℝ) ≤ M := by exact_mod_cast h
  unfold sampleSize
  linarith only [p]

theorem cdf_identity (h : 675000001 ≤ M) (x : ℝ) :
    (cdf M x-law x)*sampleSize M=err 675000000 M x := by
  rw [sub_mul,cdf,div_mul_cancel₀ _ (sample_pos h).ne',err,Nat.cast_ofNat,sampleSize,mul_comm (law x)]

theorem cdf_square (h : 1350000000 ≤ M) (x : ℝ) :
    (M:ℝ)*(cdf M x-law x)^2 < 6400 := by
  have g : 675000001 ≤ M := by omega
  have a : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have b := square_error g x
  have d := cdf_identity g x
  rw [err,Nat.cast_ofNat] at d
  unfold sampleSize at d b
  rw [← d,mul_pow] at b
  have q := pow_le_pow_left₀ a.le (sample_twice h) 2
  unfold sampleSize at q
  apply lt_of_mul_lt_mul_left _ a.le
  linarith only [b,mul_le_mul_of_nonneg_right q (sq_nonneg (cdf M x-law x))]

theorem cdf_close (h : 1350000000 ≤ M) (d : 0 < u) (v : 6400 ≤ (M:ℝ)*u^2)
    (x : ℝ) : |cdf M x-law x| < u := by
  by_contra! bad
  have p := pow_le_pow_left₀ d.le bad 2
  rw [sq_abs] at p
  linarith only [cdf_square h x,v,mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) M)]

theorem uniform_cdf (hu : 0 < u) :
    ∃ B : ℕ, ∀ M : ℕ, B ≤ M → 675000001 ≤ M ∧ ∀ x : ℝ, |cdf M x-law x| < u := by
  obtain ⟨k,h⟩ := exists_nat_gt (6400/u^2)
  refine ⟨k+1350000000,fun M e => ⟨by omega,?_⟩⟩
  have g := h.trans_le (Nat.cast_le.mpr (by omega : k ≤ M))
  exact cdf_close (by omega) hu ((div_lt_iff₀ (by positivity : 0 < u^2)).mp g).le

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
