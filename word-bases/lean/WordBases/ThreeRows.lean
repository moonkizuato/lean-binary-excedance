module
public import WordBases.EndMinors

/-! Expanding in the one or two light rows. Only their support is used. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset Matrix
variable {n : ℕ}

def hole {d : ℕ} (j : Fin (d+1)) (i : Fin d) := (j.succAbove i).val

private theorem hole_formula {d : ℕ} (j : Fin (d+1)) (i : Fin d) :
    hole j i = if i.val<j.val then i.val else i.val+1 := by
  unfold hole
  split
  · rename_i h
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  rename_i h
  rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
  rfl

theorem first_dvd (k : Fin (n+2) → ℕ)
    (A : Matrix (Fin (n+3)) (Fin (n+3)) ℤ)
    (top : ∀ j : Fin (n+3), j.val<n → A 0 j=0)
    (rest : ∀ i j, A i.succ j=nextColumn k j.val i) :
    (pascalWindow k).det ∣ ((n:ℤ)+2)*((n:ℤ)+3)*A.det := by
  rw [Matrix.det_succ_row_zero A,mul_sum]
  apply dvd_sum
  intro j _
  by_cases low : j.val<n
  · simp [top j low]
  have e : A.submatrix Fin.succ j.succAbove = sampled k (hole j) := by
    ext i l
    rw [Matrix.submatrix_apply,rest];rfl
  rw [e,mul_left_comm]
  apply dvd_mul_of_dvd_right
  apply end_pair
  · intro i hi
    rw [hole_formula,ite_eq_left (by omega)]
  all_goals simp only [hole_formula,Fin.val_castSucc,Fin.val_last];split_ifs <;> omega

theorem second_dvd (k : Fin (n+1) → ℕ)
    (A : Matrix (Fin (n+3)) (Fin (n+3)) ℤ)
    (top : ∀ i j : Fin (n+3), i.val<2 → j.val<n → A i j=0)
    (rest : ∀ (i : Fin (n+1)) j, A i.succ.succ j=nextColumn k j.val i) :
    (pascalWindow k).det ∣ ((n:ℤ)+2)*((n:ℤ)+3)*A.det := by
  rw [Matrix.det_succ_row_zero A,mul_sum]
  apply dvd_sum
  intro j _
  by_cases low : j.val<n
  · simp [top 0 j (by simp) low]
  rw [mul_left_comm]
  apply dvd_mul_of_dvd_right
  rw [Matrix.det_succ_row_zero (A.submatrix Fin.succ j.succAbove),mul_sum]
  apply dvd_sum
  intro p _
  by_cases short : p.val<n
  · have lt : (j.succAbove p).val<n := by
      change hole j p<n
      rw [hole_formula,ite_eq_left (by omega)]
      exact short
    rw [Matrix.submatrix_apply,top _ _ (by simp) lt]
    simp
  let w (i : Fin (n+1)) := hole j (p.succAbove i)
  have e : (A.submatrix Fin.succ j.succAbove).submatrix Fin.succ p.succAbove =
      sampled k w := by
    ext i l
    rw [Matrix.submatrix_apply,Matrix.submatrix_apply,rest];rfl
  rw [e,mul_left_comm]
  apply dvd_mul_of_dvd_right
  apply end_single
  · intro i hi
    have v : p.succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (show i.val<p.val by omega)
    unfold w
    rw [v,hole_formula,Fin.val_castSucc,ite_eq_left (by omega)]
  have y := hole_formula p (Fin.last n)
  change (p.succAbove (Fin.last n)).val=_ at y
  rw [Fin.val_last] at y
  unfold w
  rw [hole_formula]
  split_ifs at * <;> omega

theorem unit_volume_dvd {s r : ℕ} (k : Fin s → ℕ) {d : ℤ}
    (ok : d^2=1) (h : (pascalWindow k).det ∣ ((r:ℤ)+2)*((r:ℤ)+3)*d) :
    volume k ∣ (r+2)*(r+3) := by
  have hx := dvd_mul_of_dvd_left h d
  rw [mul_assoc _ d d,← sq,ok,mul_one] at hx
  have a : ((pascalWindow k).det.natAbs:ℤ) ∣ ((r:ℤ)+2)*((r:ℤ)+3) := by
    simpa using hx
  unfold volume
  exact_mod_cast a

end WordBases.Pieces.WindowPoly
