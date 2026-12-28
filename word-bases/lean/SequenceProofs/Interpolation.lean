module

public import SequenceProofs.Stirling

/-!
# The defining linear systems of A379817

We number rows and columns from 0, subtracting 1 from the indices i and j
in the original system. We prove existence and uniqueness over ℚ by column
elimination. The pivot at step k is ((k+1)!)², including the first pivot 1.
-/

@[expose] public section

open Finset

namespace SequenceProofs

/-- Entry (i,j) of the infinite matrix underlying the interpolation problem. -/
def entry (i j : ℕ) : ℚ := a329369 (2^j * (2^(i+1)-1))

theorem entry_moment (i j : ℕ) :
    entry i j = (moment (2^i-1) j : ℚ) := by
  simp only [entry, mersenne_succ i, moment, Int.cast_natCast]

/-- Add the signed lower columns to column k. The resulting matrix is
lower triangular up to a diagonal rescaling. -/
theorem column_reduction (i k : ℕ) :
    entry i k + (∑ j ∈ range k, (coeff k j : ℚ) * entry i j) =
      ((k+1).factorial : ℚ)^2 * Nat.stirlingSecond (i+1) (k+1) := by
  simp only [entry_moment]
  have h := congrArg (fun a : ℤ => (a : ℚ)) (moment_reduced (2^i-1) k)
  rw [row_mersenne] at h
  simpa only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h

theorem column_above {i k : ℕ} (h : i < k) :
    entry i k + (∑ j ∈ range k, (coeff k j : ℚ) * entry i j) = 0 := by
  rw [column_reduction, Nat.stirlingSecond_eq_zero_of_lt (by omega)]
  simp

theorem column_diagonal (k : ℕ) :
    entry k k + (∑ j ∈ range k, (coeff k j : ℚ) * entry k j) =
      ((k+1).factorial : ℚ)^2 := by
  rw [column_reduction, Nat.stirlingSecond_self]
  simp

/-- A direct proof of nonsingularity for every leading square submatrix. -/
theorem kernel_trivial (k : ℕ) (v : ℕ → ℚ)
    (hv : ∀ i < k, (∑ j ∈ range k, v j * entry i j) = 0) :
    ∀ j < k, v j = 0 := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    let u := fun j => v j - v k * (coeff k j : ℚ)
    have hu (i : ℕ) (hi : i < k) : (∑ j ∈ range k, u j * entry i j) = 0 := by
      have hi' := hv i (by omega)
      rw [sum_range_succ] at hi'
      have hc := column_above hi
      have he := eq_neg_of_add_eq_zero_left hc
      rw [he, mul_neg, ← sub_eq_add_neg] at hi'
      simp only [u, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
      exact hi'
    have hrepl (j : ℕ) (hj : j < k) : v j = v k * (coeff k j : ℚ) :=
      sub_eq_zero.mp (ih u hu j hj)
    have hdiag := hv k (Nat.lt_succ_self k)
    rw [sum_range_succ] at hdiag
    have hz : v k * ((k+1).factorial : ℚ)^2 = 0 := by
      rw [← column_diagonal, mul_add, mul_sum, add_comm, ← hdiag]
      congr 1
      refine sum_congr rfl ?_
      intro j hj
      rw [hrepl j (mem_range.mp hj), mul_assoc]
    have hne : ((k+1).factorial : ℚ)^2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
    have hk := (mul_eq_zero.mp hz).resolve_right hne
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · rw [hrepl j h, hk, zero_mul]
    · exact hk

/-- The original k equations in k unknowns, with zero-based indices. -/
def Solves (k : ℕ) (r : Fin k → ℚ) : Prop :=
  ∀ i : Fin k, entry i k = ∑ j : Fin k, r j * entry i j

/-- The candidate coefficient in column j+1 of the source. -/
def solution (k : ℕ) (j : Fin k) : ℚ := -(coeff k j : ℚ)

theorem solution_solves (k : ℕ) : Solves k (solution k) := by
  intro i
  have h := column_above i.isLt
  rw [← Fin.sum_univ_eq_sum_range (fun j => (coeff k j : ℚ) * entry i j) k] at h
  simp only [solution, neg_mul, sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left h

theorem solution_unique {k : ℕ} {r : Fin k → ℚ} (hr : Solves k r) :
    r = solution k := by
  let v := fun j : ℕ => if h : j < k then r ⟨j,h⟩ - solution k ⟨j,h⟩ else 0
  have hv (i : ℕ) (hi : i < k) : (∑ j ∈ range k, v j * entry i j) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => v j * entry i j) k]
    simp only [v, dite_eq_left (Fin.isLt _), Fin.eta, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr ((hr ⟨i,hi⟩).symm.trans (solution_solves k ⟨i,hi⟩))
  funext j
  have h := kernel_trivial k v hv j j.isLt
  simpa [v, j.isLt, sub_eq_zero] using h

/-- A379817, second conjecture, including existence and uniqueness over ℚ. -/
theorem a379817_unique_coefficients (k : ℕ) :
    (∃! r : Fin k → ℚ, Solves k r) ∧
    ∀ r : Fin k → ℚ, Solves k r →
      ∀ j : Fin k, r j = -(signedFirst (k+2) (j.val+2) : ℚ) := by
  refine ⟨⟨solution k, solution_solves k, fun _ hr => solution_unique hr⟩, ?_⟩
  intro r hr j
  rw [solution_unique hr]
  rfl

end SequenceProofs
