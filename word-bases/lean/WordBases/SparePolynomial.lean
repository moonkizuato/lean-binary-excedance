module
public import WordBases.SpareSurject

/-! Construct the binomial polynomials over the rationals. Their values are
integers at every integer, including negative arguments. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

open Polynomial

def IntegerValued (P : ℚ[X]) : Prop := ∀ z : ℤ, ∃ w : ℤ, P.eval (z:ℚ)=(w:ℚ)

noncomputable def falling : ℕ → ℚ[X]
  | 0 => 1
  | j+1 => falling j * (X-C (j:ℚ)) * C (((j:ℚ)+1)⁻¹)

theorem falling_degree (j : ℕ) : (falling j).natDegree≤j := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling]
    apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    omega

theorem falling_nat (m j : ℕ) : (falling j).eval (m:ℚ)=(m.choose j:ℚ) := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling,eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_C,ih]
    have nz : (j:ℚ)+1 ≠ 0 := by positivity
    rw [← div_eq_mul_inv,div_eq_iff nz]
    by_cases e : j≤m
    · have a := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq m j)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub e] at a
      exact a.symm
    rw [Nat.choose_eq_zero_of_lt (show m<j by omega),
      Nat.choose_eq_zero_of_lt (show m<j+1 by omega)]
    simp

theorem falling_neg (m j : ℕ) :
    (falling j).eval (-((m:ℚ)+1))=(-1:ℚ)^j*(m+j).choose j := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling,eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_C,ih]
    have nz : (j:ℚ)+1 ≠ 0 := by positivity
    rw [← div_eq_mul_inv,div_eq_iff nz,← Nat.add_assoc,pow_succ]
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (m+j) j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one] at h
    rw [mul_assoc ((-1:ℚ)^j * -1),← h]
    ring

theorem falling_integral (j : ℕ) : IntegerValued (falling j) := by
  intro z
  cases z with
  | ofNat m => exact ⟨m.choose j,by simpa using falling_nat m j⟩
  | negSucc m =>
    refine ⟨(-1:ℤ)^j*(m+j).choose j,?_⟩
    rw [Int.negSucc_eq]
    push_cast
    exact falling_neg m j

noncomputable def buildPoly (z : ℤ) (c : Fin (n+1) → ℤ) : ℚ[X] :=
  C (z:ℚ) + ∑ j : Fin (n+1), falling (j.val+1)*C (c j:ℚ)

theorem build_degree (z : ℤ) (c : Fin (n+1) → ℤ) : (buildPoly z c).natDegree≤n+1 := by
  rw [buildPoly]
  apply natDegree_add_le_of_degree_le
  · simp
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero]
  exact (falling_degree _).trans (by omega)

theorem build_integral (z : ℤ) (c : Fin (n+1) → ℤ) : IntegerValued (buildPoly z c) := by
  intro t
  choose v h using fun i : Fin (n+1) => falling_integral (i.val+1) t
  refine ⟨z+∑ j, v j*c j,?_⟩
  simp only [buildPoly,eval_add,eval_C,eval_finsetSum,eval_mul,h]
  push_cast
  rfl

end WordBases.Pieces.WindowPoly.Spare
