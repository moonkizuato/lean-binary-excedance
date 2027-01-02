module
public import WordBases.FoldMixtureExcess

/-! Uniform limits for the constant correction, and a uniform upper bound for all monotone corrections with any choice at ties. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem uniform_success (hu : 0 < u) :
    ∃ B : ℕ, ∀ M : ℕ, B ≤ M → 675000001 ≤ M ∧
      ∀ (z : ℝ) (g : ℕ → ℤ), Near (fun _ => z) g → |fraction g M-success z| < u := by
  obtain ⟨k,h⟩ := exists_nat_gt (25600/u^2)
  refine ⟨k+1350000000,fun M e => ⟨by omega,fun z g q => ?_⟩⟩
  have v := (div_lt_iff₀ (by positivity : 0 < u^2)).mp
    (h.trans_le (Nat.cast_le.mpr (by omega : k ≤ M)))
  by_contra! bad
  have p := pow_le_pow_left₀ hu.le bad 2
  rw [sq_abs] at p
  linarith only [fraction_error (by omega : 1350000000 ≤ M) q,v,
    mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) M)]

theorem small_budget (h : 1350000000 ≤ M) (q : Near dft pred) (p : 0 ≤ u)
    (v : 600+95*variation dft M < 54*u*(groupIndex M:ℝ)) :
    fraction pred M < 40/93+u :=
  lt_of_not_ge fun b => v.not_ge (excess_cost h q p b)

theorem uniform_monotone (hu : 0 < u) :
    ∃ B : ℕ, ∀ M : ℕ, B ≤ M → 675000001 ≤ M ∧
      ∀ (f : ℕ → ℝ) (g : ℕ → ℤ), OneWay f 675000001 M → Near f g →
        fraction g M < 40/93+u := by
  obtain ⟨k,h⟩ := exists_nat_gt (1075/(54*u))
  refine ⟨cycle k+1350000000,fun M e => ⟨by omega,fun f g a q => ?_⟩⟩
  have t := (group_le (M:=M) (by omega : 1 ≤ M)).mpr (show cycle k ≤ M by omega)
  have v := (div_lt_iff₀ (by positivity : 0 < 54*u)).mp
    (h.trans_le (Nat.cast_le.mpr t))
  by_contra! p
  linarith only [v,cost_inequality (by omega : 1350000000 ≤ M) hu.le p
    (one_way_upper (by omega) a q)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
