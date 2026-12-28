module
public import WordBases.SpareCutoff

/-! Finite differences on the full interval, with no bound on the
number of omitted nodes. All indices in this file include zero. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Polynomial
variable {M D i j p q a b : ℕ} {H : Finset ℕ}

def signed (i t : ℕ) : ℤ := (-1:ℤ)^(i-t) * i.choose t

def delta (f : ℕ → ℤ) (i : ℕ) : ℤ := ∑ t ∈ range (i+1), signed i t * f t

theorem delta_iter (f : ℕ → ℤ) (i : ℕ) :
    (fwdDiff 1)^[i] f 0 = delta f i := by
  simp [delta,signed,fwdDiff_iter_eq_sum_shift]

theorem delta_newton (f : ℕ → ℤ) (t : ℕ) :
    ∑ i ∈ range (t+1), (t.choose i:ℤ)*delta f i = f t := by
  simpa [nsmul_eq_mul,delta_iter] using (shift_eq_sum_fwdDiff_iter (1:ℕ) f t 0).symm

theorem delta_right (g : ℕ → ℤ) :
    ∃ f : ℕ → ℤ, ∀ i, delta f i = g i := by
  let f := fun t : ℕ => ∑ i ∈ range (t+1), (t.choose i:ℤ)*g i
  refine ⟨f,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have eq := delta_newton f i
    conv_rhs at eq => unfold f
    rw [sum_range_succ,sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,one_mul] at eq
    have same : ∑ j ∈ range i, (i.choose j:ℤ)*delta f j =
        ∑ j ∈ range i, (i.choose j:ℤ)*g j :=
      sum_congr rfl (fun j hj => by rw [ih j (mem_range.mp hj)])
    rwa [same,add_right_inj] at eq

theorem delta_zero {P : ℚ[X]} (deg : P.natDegree≤D) (f : ℕ → ℤ)
    (ev : ∀ t : ℕ, t≤M → P.eval (t:ℚ)=(f t:ℚ)) (lo : D < i) (hi : i≤M) :
    delta f i=0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (P:=P) (n:=i) (deg.trans_lt lo)) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  have e : (delta f i:ℚ) = 0 := by
    refine Eq.trans ?_ h
    unfold delta signed
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro t ht
    have tm : t≤M := by rw [mem_range] at ht; omega
    simp only [nsmul_eq_mul,mul_one,zero_add,ev t tm,zsmul_eq_mul,Int.cast_mul]
  exact_mod_cast e

theorem delta_fill (f : ℕ → ℤ)
    (vanish : ∀ i, D < i → i≤M → delta f i=0) :
    ∃ P : ℚ[X], P.natDegree ≤ D ∧ IntegerValued P ∧
      ∀ t : ℕ, t≤M → P.eval (t:ℚ)=(f t:ℚ) := by
  let P := ∑ i ∈ range (D+1), falling i * C (delta f i:ℚ)
  refine ⟨P,?_,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    exact (falling_degree i).trans (Nat.le_of_lt_succ (mem_range.mp hi))
  · intro z
    choose v hv using fun i => falling_integral i z
    refine ⟨∑ i ∈ range (D+1), v i * delta f i,?_⟩
    simp only [P,eval_finsetSum,eval_mul,eval_C,hv,Int.cast_sum,Int.cast_mul]
  intro t tm
  let term := fun i => (t.choose i:ℤ)*delta f i
  have trunc : ∑ i ∈ range (D+1), term i = ∑ i ∈ range (t+1), term i := by
    rcases le_total t D with h|h
    · symm
      apply sum_subset (range_mono (by omega))
      intro i _ sub
      rw [mem_range] at sub
      simp [term,Nat.choose_eq_zero_of_lt (show t < i by omega)]
    apply sum_subset (range_mono (by omega))
    intro i hi sub
    rw [mem_range] at sub hi
    simp [term,vanish i (by omega) (by omega)]
  have e := congrArg (Int.cast : ℤ → ℚ) (trunc.trans (delta_newton f t))
  simpa only [term,P,eval_finsetSum,eval_mul,eval_C,falling_nat,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast] using e

end WordBases.Pieces.WindowPoly.Spare
