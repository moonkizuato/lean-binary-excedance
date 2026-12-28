module
public import WordBases.SingleStable

/-! A finite obstruction to unimodularity, checked using integer arithmetic.
A common divisor of all entries of Mv must divide the entries of v. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Matrix Finset

theorem obstruction {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {p : ℤ} {v : Fin n → ℤ}
    (det : M.det ^ 2 = 1) (row : ∀ i, p ∣ (M *ᵥ v) i) (j : Fin n) : p ∣ v j := by
  have g : p ∣ (M.adjugate *ᵥ M *ᵥ v) j := by
    change p ∣ ∑ i, M.adjugate j i * (M *ᵥ v) i
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (row i) _
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at g
  have h := dvd_mul_of_dvd_left g M.det
  rwa [mul_right_comm, ← pow_two, det, one_mul] at h

theorem unit_from_right {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (R : Matrix (Fin n) (Fin n) ℤ) (eq : M * R = 1) : M.det ^ 2 = 1 := by
  have h := congrArg Matrix.det eq
  rw [Matrix.det_mul, Matrix.det_one, Int.mul_eq_one_iff_eq_one_or_neg_one] at h
  rcases h with h|h <;> rw [h.1] <;> decide

theorem unit_rows_injective {n m : ℕ} {W : Fin n → ℕ}
    (det : (Tiles.diagonal m W).det ^ 2 = 1) : Function.Injective W := by
  intro i j e
  by_contra ne
  have h : Tiles.diagonal m W i = Tiles.diagonal m W j := by
    funext r
    simp [Tiles.diagonal, e]
  rw [Matrix.det_zero_of_row_eq ne h] at det
  norm_num at det

end WordBases.Pieces.WindowPoly
