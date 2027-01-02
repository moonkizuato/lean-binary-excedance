module
public import WordBases.FoldMixtureFive
public import WordBases.FoldMixtureTrack

/-! For the unrounded estimate, the worst error over every infinite tail has a unique optimal constant correction. The worst size is also obtained arbitrarily closely. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def radius (z : ℝ) := 53/27+|z-1|

theorem radius_error (h : 675000001 ≤ n) (z : ℝ) : |targetShift n-z| ≤ radius z := by
  have a := count_error h
  rw [trend_error] at a
  rw [targetShift,radius,abs_le]
  constructor <;> linarith only [a,le_abs_self (z-1),neg_le_abs (z-1)]

theorem radius_tight (z : ℝ) (p : 0 < u) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ 675000001 ≤ n ∧ radius z-u < |targetShift n-z| := by
  rcases le_total z 1 with h|h
  · obtain ⟨n,a,b,t⟩ := recurrent (by norm_num : (-26:ℝ) ≤ 80) le_rfl (27*u)
      (by positivity) B
    refine ⟨n,a,b,?_⟩
    rw [trend_error,abs_lt] at t
    rw [targetShift,radius,abs_of_nonpos (sub_nonpos.mpr h)]
    exact lt_of_lt_of_le (by linarith only [t]) (le_abs_self _)
  obtain ⟨n,a,b,t⟩ := recurrent le_rfl (by norm_num : (-26:ℝ) ≤ 80) (27*u)
    (by positivity) B
  refine ⟨n,a,b,?_⟩
  rw [trend_error,abs_lt] at t
  rw [targetShift,radius,abs_of_nonneg (sub_nonneg.mpr h)]
  exact lt_of_lt_of_le (by linarith only [t]) (neg_le_abs _)

theorem best_radius (z : ℝ) : 53/27 ≤ radius z ∧ (radius z=53/27 ↔ z=1) := by
  rw [radius,add_eq_left,abs_eq_zero,sub_eq_zero]
  exact ⟨le_add_of_nonneg_right (abs_nonneg _),Iff.rfl⟩

theorem miss_twice (z : ℝ) (q : Near (fun _ => z) pred) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ 675000001 ≤ n ∧ 2 ≤ |(count3 n:ℤ)-pred n| := by
  obtain ⟨n,a,b,t⟩ := radius_tight z (by norm_num : (0:ℝ)<1/3) B
  refine ⟨n,a,b,?_⟩
  by_contra! e
  have s : |(count3 n:ℤ)-pred n| ≤ 1 := by omega
  have u : |(count3 n:ℝ)-(pred n:ℝ)| ≤ 1 := by exact_mod_cast s
  rw [targetShift,lt_abs] at t
  rcases t with t|t <;>
    linarith only [t,abs_le.mp (q n b),abs_le.mp u,(best_radius z).1]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
