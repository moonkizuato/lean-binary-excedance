module
public import WordBases.PascalGap

/-! The minor obtained by skipping the penultimate binomial column.
Sum a one-step binomial identity against the cofactors, first by rows,
then by columns. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset Matrix
variable {n : ℕ}

def excess (k : Fin n → ℕ) : ℤ := ∑ i, ((k i:ℤ)-(i.val:ℤ))

def beyond (k : Fin (n+1) → ℕ) (i : Fin (n+1)) : ℤ :=
  ((k i+1).choose (n+2):ℤ)

def skipped (k : Fin (n+1) → ℕ) :=
  (pascalWindow k).updateCol (Fin.last n) (beyond k)

private theorem raise_choose (a j : ℕ) :
    ((a:ℤ)-(j:ℤ)) * ((a+1).choose (j+1):ℤ) =
      ((j:ℤ)+2) * ((a+1).choose (j+2):ℤ) := by
  by_cases h : j≤a
  · rw [mul_comm ((j:ℤ)+2),show (j:ℤ)+2=↑(j+1+1) by push_cast;ring,
      ← Nat.cast_mul,Nat.choose_succ_right_eq,Nat.cast_mul,
      show a+1-(j+1)=a-j by omega,Nat.cast_sub h,mul_comm]
  rw [Nat.choose_eq_zero_of_lt (show a+1<j+1 by omega),
    Nat.choose_eq_zero_of_lt (show a+1<j+2 by omega)]
  simp

private theorem adj_weight (k : Fin n → ℕ) :
    excess k * (pascalWindow k).det =
    ∑ j, ∑ i, (pascalWindow k).adjugate j i *
      (((k i:ℤ)-(j.val:ℤ)) * pascalWindow k i j) := by
  let H := pascalWindow k
  change excess k*H.det = ∑ j, ∑ i, H.adjugate j i *
    (((k i:ℤ)-(j.val:ℤ)) * H i j)
  calc
    _ = (∑ i, (k i:ℤ)*H.det) - (∑ j : Fin n, (j.val:ℤ)*H.det) := by
      rw [excess,sum_sub_distrib,sub_mul,sum_mul,sum_mul]
    _ = (∑ i, ∑ j, (k i:ℤ)*(H i j * H.adjugate j i)) -
      (∑ j, ∑ i, (j.val:ℤ)*(H i j * H.adjugate j i)) := by
      congr 1
      · apply sum_congr rfl
        intro i _
        rw [← mul_sum,← Matrix.det_eq_sum_mul_adjugate_row]
      · apply sum_congr rfl
        intro j _
        rw [← mul_sum,← Matrix.det_eq_sum_mul_adjugate_col]
    _ = _ := by
      rw [sum_comm,← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring

private theorem next_zero (k : Fin (n+1) → ℕ) (j : Fin n) :
    (∑ i, (pascalWindow k).adjugate j.castSucc i *
      ((k i+1).choose (j.val+2):ℤ)) = 0 := by
  let H := pascalWindow k
  have a := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ =>
    M j.castSucc j.succ) (Matrix.adjugate_mul H)
  simp only [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,
    ite_eq_right (ne_of_lt Fin.castSucc_lt_succ),smul_zero] at a
  exact a

theorem skip_minor (k : Fin (n+1) → ℕ) :
    excess k * (pascalWindow k).det = ((n:ℤ)+2) * (skipped k).det := by
  rw [adj_weight]
  simp only [pascalWindow,Matrix.of_apply,raise_choose]
  rw [sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
  · rw [skipped,← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
    simp only [Fin.val_last,Matrix.mulVec,dotProduct,mul_sum,beyond,pascalWindow]
    apply sum_congr rfl
    intro i _
    ring
  intro j _ ne
  obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last ne
  calc
    _ = ((j.val:ℤ)+2) * ∑ i, (pascalWindow k).adjugate j.castSucc i *
          ((k i+1).choose (j.val+2):ℤ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        simp only [Fin.val_castSucc,pascalWindow]
        ring
    _ = 0 := by rw [next_zero,mul_zero]

end WordBases.Pieces.WindowPoly
