module
public import WordBases.ManyLights

/-! A missing node after exactly g heavy nodes forces the initial
binomial determinant to have magnitude at least (s+1 choose g+1). -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {s z g : ℕ} {k : Fin s → ℕ}

/-- Nodes are k i + 1 and the missing node is z + 1. -/
def Vacancy (k : Fin s → ℕ) (g z : ℕ) :=
  (∀ i, i.val<g → k i<z) ∧ (∀ i, g≤ i.val → z<k i)

private theorem product_indices (s : ℕ) :
    ∏ i : Fin s, (i.val+1) = s.factorial := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ]
    simp only [Fin.val_castSucc,Fin.val_last,ih,mul_comm]

private theorem vacancy_product (h : StrictMono k) (a : Vacancy k g z) (hg : g≤s) :
    (s+1).factorial ≤ (g+1) * ∏ i, (k i+1) := by
  have zg : g ≤ z := by
    by_cases e : g=0
    · omega
    let j : Fin s := ⟨g-1,by omega⟩
    have m := a.1 j (by unfold j; simp;omega)
    have u := sorted_bound h j
    have : j.val=g-1 := rfl
    omega
  have skip (i : Fin s) : g≤ i.val → i.val < k i := by
    cases s with
    | zero => exact Fin.elim0 i
    | succ n =>
      induction i using Fin.induction with
      | zero => intro p; exact lt_of_le_of_lt (Nat.zero_le _) (a.2 _ p)
      | succ i ih =>
        intro p
        by_cases b : g ≤ i.castSucc.val
        · have t := h (Fin.castSucc_lt_succ (i:=i))
          have u := ih b
          simp only [Fin.val_castSucc,Fin.val_succ] at *
          omega
        have t := a.2 _ p
        simp only [Fin.val_castSucc,Fin.val_succ] at b p ⊢
        omega
  let v : Fin (s+1) := ⟨g,by omega⟩
  rw [← product_indices,Fin.prod_univ_succAbove _ v]
  apply Nat.mul_le_mul_left (g+1)
  apply Finset.prod_le_prod
  intro i _
  rcases lt_or_ge i.castSucc v with l|l
  · rw [Fin.succAbove_of_castSucc_lt v i l]
    exact Nat.succ_le_succ (sorted_bound h i)
  rw [Fin.succAbove_of_le_castSucc v i l]
  exact Nat.succ_le_succ (skip i l)

theorem vacancy_lower (h : StrictMono k) (a : Vacancy k g z) (hg : g≤s) :
    (s+1).choose (g+1) ≤ volume k := by
  induction s generalizing g z with
  | zero =>
    have e : g=0 := by omega
    simp [e,volume]
  | succ n ih =>
    have lower : (n+1).choose g ≤ volume (reduced k) := by
      cases g with
      | zero =>
        rw [Nat.choose_zero_right]
        exact Nat.one_le_iff_ne_zero.mpr
          (Int.natAbs_ne_zero.mpr (heavy_nonsingular (strict_reduced h)))
      | succ g =>
        have start : k 0 < z := a.1 0 (by simp)
        apply ih (strict_reduced h) (z:=z-(k 0+1)) _ (by omega)
        constructor
        · intro i l
          have f := a.1 i.succ (by simp [l])
          have d := h (Fin.succ_pos i)
          unfold reduced
          omega
        · intro i l
          have f := a.2 i.succ (by simpa using l)
          unfold reduced
          omega
    have m := Nat.mul_le_mul (vacancy_product h a hg) lower
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (g+1)*(n+1).factorial by positivity)
    calc
      _ = (n+1+1).factorial * (n+1).choose g := by
        rw [Nat.factorial_succ (n+1)]
        rw [mul_assoc (n+1+1),mul_left_comm (n+1+1),Nat.add_one_mul_choose_eq]
        ring
      _ ≤ _ := m
      _ = (g+1)*(n+1).factorial * volume k := by
        rw [mul_assoc (g+1) (n+1).factorial,volume_drop h,mul_assoc]

end WordBases.Pieces.WindowPoly
