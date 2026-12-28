module
public import WordBases.SparePolynomial
public import WordBases.NewtonGuard

/-! An integer-valued polynomial of bounded degree has integral forward
differences. Evaluate it in the nonconstant Pascal coordinates. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

open Polynomial
variable {P : ℚ[X]}

theorem IntegerValued.differences (h : IntegerValued P) (j : ℕ) (z : ℤ) :
    ∃ w : ℤ, (fwdDiff 1)^[j] P.eval (z:ℚ)=(w:ℚ) := by
  induction j generalizing z with
  | zero => exact h z
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih (z+1)
    obtain ⟨b,hb⟩ := ih z
    rw [Int.cast_add,Int.cast_one] at ha
    refine ⟨a-b,?_⟩
    rw [Function.iterate_succ_apply']
    change (fwdDiff 1)^[j] P.eval ((z:ℚ)+1) - _=_
    rw [ha,hb,Int.cast_sub]

theorem evaluate_newton (deg : P.natDegree≤n+1) (u : ℕ) :
    P.eval (u:ℚ) = P.eval 0 +
      ∑ j : Fin (n+1), (u.choose (j.val+1):ℚ)*(fwdDiff 1)^[j.val+1] P.eval 0 := by
  let f := fun j => (u.choose j:ℚ)*(fwdDiff 1)^[j] P.eval 0
  have at_u := shift_eq_sum_fwdDiff_iter (1:ℚ) P.eval u 0
  simp only [nsmul_eq_mul,mul_one,zero_add] at at_u
  have same : ∑ j ∈ range (u+1), f j=∑ j ∈ range (n+1+1), f j := by
    rcases le_total u (n+1) with e|e
    · apply sum_subset (range_mono (by omega))
      intro j _ hj
      have lt : u<j := by rw [mem_range] at hj;omega
      simp [f,Nat.choose_eq_zero_of_lt lt]
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have lt : P.natDegree<j := by rw [mem_range] at hj;omega
    simp [f,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt lt]
  change P.eval (u:ℚ) = ∑ j ∈ range (u+1), f j at at_u
  rw [at_u,same,Finset.sum_range_succ',← Fin.sum_univ_eq_sum_range,add_comm]
  simp [f]

theorem IntegerValued.coordinates (h : IntegerValued P) (deg : P.natDegree≤n+1) :
    ∃ c : Fin (n+1) → ℤ, ∀ u : ℕ, P.eval (u:ℚ) = P.eval 0 +
      ∑ j : Fin (n+1), (u.choose (j.val+1):ℚ)*(c j:ℚ) := by
  choose c hc using fun j : Fin (n+1) => h.differences (j.val+1) 0
  simp only [Int.cast_zero] at hc
  refine ⟨c,fun u => ?_⟩
  rw [evaluate_newton deg]
  simp only [hc]

theorem build_origin (z : ℤ) (c : Fin (n+1) → ℤ) :
    (buildPoly z c).eval 0=(z:ℚ) := by
  have v (j : ℕ) : (falling (j+1)).eval 0=0 := by simpa using falling_nat 0 (j+1)
  simp [buildPoly,eval_finsetSum,v]

theorem build_at (z : ℤ) (c : Fin (n+1) → ℤ) (y : Fin n → ℕ) (i : Fin n) :
    (buildPoly z c).eval (y i:ℚ)=(z:ℚ)+evaluate y c i := by
  simp [buildPoly,eval_finsetSum,falling_nat,evaluate]

end WordBases.Pieces.WindowPoly.Spare
