module
public import WordBases.FlatCount

/-! A sharp gap above the smallest nonzero determinant of a binomial
window. Labels are sorted. Nonconsecutive rows cannot give volumes
strictly between one and the dimension plus one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {n : ℕ} {k : Fin n → ℕ}

def volume (k : Fin n → ℕ) := (pascalWindow k).det.natAbs

def lastRaised (n : ℕ) (i : Fin n) := if i.val+1=n then i.val+1 else i.val

theorem index_prod (n : ℕ) : (∏ i : Fin n, (i.val+1))=n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc,Nat.factorial_succ]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    exact Nat.mul_comm _ _

theorem volume_scale (k : Fin n → ℕ) :
    n.factorial * volume k = (∏ i, (k i+1)) * (pascalBase k).det.natAbs := by
  have e := congrArg Int.natAbs (pascal_scale k)
  simpa only [volume,index_prod,Int.natAbs_mul,Int.natAbs_natCast] using e

private theorem shifted_bound {k : Fin (n+1) → ℕ} (h : StrictMono k) (e : k 0≠0)
    (i : Fin (n+1)) : i.val+1 ≤ k i := by
  induction i using Fin.induction with
  | zero => rw [Fin.val_zero];omega
  | succ i ih =>
    have g := h (Fin.castSucc_lt_succ (i:=i))
    simp only [Fin.val_succ]
    simp only [Fin.val_castSucc] at ih
    omega

private theorem strict_last {k : Fin (n+1) → ℕ} (h : StrictMono k) (e : ¬∀ i, k i=i.val) :
    n+1 ≤ k (Fin.last n) := by
  by_contra small
  apply e
  intro i
  have b : k i≤ i.val := by
    induction i using Fin.reverseInduction with
    | last => rw [Fin.val_last];omega
    | cast i ih =>
      have g := h (Fin.castSucc_lt_succ (i:=i))
      rw [Fin.val_castSucc]
      rw [Fin.val_succ] at ih
      omega
  exact le_antisymm b (sorted_bound h i)

private theorem base_peel {k : Fin (n+1) → ℕ} (h : StrictMono k) (e : k 0=0) :
    (pascalBase k).det = (pascalWindow (fun i : Fin n => k i.succ-1)).det := by
  rw [Matrix.det_succ_row_zero,sum_eq_single_of_mem 0 (mem_univ _)]
  · simp only [Fin.val_zero,pow_zero,pascalBase,Matrix.of_apply,
      Nat.choose_zero_right,Nat.cast_one,one_mul,Fin.succAbove_zero]
    congr 1
    ext i j
    have t := h (Fin.succ_pos i)
    simp only [Matrix.submatrix_apply,Matrix.of_apply,pascalWindow,Fin.val_succ]
    rw [Nat.sub_add_cancel (by omega)]
  intro i _ ne
  have g := Fin.pos_of_ne_zero ne
  simp only [pascalBase,Matrix.of_apply,e,Nat.choose_eq_zero_of_lt
    (show 0< i.val from g),Nat.cast_zero,mul_zero,zero_mul]

private theorem shifted_product (n : ℕ) :
    (∏ i : Fin n, (i.val+1+1))=n.factorial*(n+1) := by
  have g := index_prod (n+1)
  rw [Fin.prod_univ_succ,Nat.factorial_succ] at g
  simpa only [Fin.val_zero,zero_add,one_mul,Fin.val_succ,Nat.mul_comm (n+1)] using g

private theorem last_product (n : ℕ) :
    (∏ i, (lastRaised (n+1) i+1))=n.factorial*(n+2) := by
  rw [Fin.prod_univ_castSucc]
  have e (i : Fin n) : lastRaised (n+1) i.castSucc=i.val := by
    rw [lastRaised,Fin.val_castSucc,ite_eq_right (by omega)]
  simp only [e,index_prod]
  simp [lastRaised]

private theorem label_product {a b : Fin n → ℕ} (lo : ∀ i, a i ≤ b i)
    (hi : (∏ i, (b i+1)) ≤ ∏ i, (a i+1)) :
    b=a := by
  funext i
  by_contra ne
  exact (not_lt.mpr hi) (prod_lt_prod₀ (fun j _ => Nat.succ_pos (a j))
    (fun j _ => Nat.succ_le_succ (lo j))
    ⟨i,mem_univ _,Nat.succ_lt_succ (lt_of_le_of_ne (lo i) (Ne.symm ne))⟩)

private theorem first_skip {k : Fin (n+1) → ℕ} (h : StrictMono k) (e : k 0≠0)
    (d : 0<volume k) (hi : volume k ≤ n+1+1) :
    volume k=n+1+1 ∧ k=(fun i => i.val+1) := by
  have a := volume_scale k
  have p := Nat.factorial_pos (n+1)
  have nz : 0<(pascalBase k).det.natAbs := by
    have u := Nat.mul_pos p d
    rw [a] at u
    exact Nat.pos_of_mul_pos_left u
  have b : (∏ i, (k i+1)) ≤ (n+1).factorial*volume k :=
    a.symm ▸ Nat.le_mul_of_pos_right _ nz
  have eq : k=(fun i => i.val+1) := by
    apply label_product (shifted_bound h e)
    rw [shifted_product]
    exact b.trans (Nat.mul_le_mul_left _ hi)
  refine ⟨le_antisymm hi ?_,eq⟩
  conv_lhs at b => rw [eq,shifted_product]
  exact Nat.le_of_mul_le_mul_left b p

private theorem last_skip {k : Fin (n+1) → ℕ} (h : StrictMono k) (e : k 0=0)
    (diff : ¬∀ i, k i=i.val) (tail : n+1 ≤ volume (fun i : Fin n => k i.succ-1))
    (hi : volume k ≤ n+1+1) :
    volume k=n+1+1 ∧ k=lastRaised (n+1) := by
  have a := volume_scale k
  rw [base_peel h e] at a
  have p := Nat.factorial_pos n
  have b : (∏ i, (k i+1)) ≤ n.factorial * volume k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ tail
      _ = (n+1).factorial * volume k := a.symm
      _ = _ := by rw [Nat.factorial_succ,Nat.succ_eq_add_one]; ring
  have eq : k=lastRaised (n+1) := by
    apply label_product _ (b.trans (show n.factorial*volume k ≤ ∏ i, (lastRaised (n+1) i+1) by
      rw [last_product]
      exact Nat.mul_le_mul_left _ hi))
    intro i
    rw [lastRaised]
    split
    · rename_i g
      have eq : i=Fin.last n := Fin.ext (by rw [Fin.val_last];omega)
      rw [eq,Fin.val_last]
      exact strict_last h diff
    · exact sorted_bound h i
  refine ⟨le_antisymm hi ?_,eq⟩
  conv_lhs at b => rw [eq,last_product]
  exact Nat.le_of_mul_le_mul_left b p

theorem pascal_gap (h : StrictMono k) (d : 0<volume k) (hi : volume k ≤ n+1) :
    (∀ i, k i=i.val) ∨
    (volume k=n+1 ∧ (k=(fun i => i.val+1) ∨ k=lastRaised n)) := by
  induction n with
  | zero => exact Or.inl (fun i => Fin.elim0 i)
  | succ n ih =>
    by_cases diff : ∀ i, k i=i.val
    · exact Or.inl diff
    right
    by_cases e : k 0=0
    · let t := fun i : Fin n => k i.succ-1
      have pos (i : Fin n) : 0 < k i.succ := by have := h (Fin.succ_pos i);omega
      have ht : StrictMono t := by
        intro i j le
        have := h (Fin.strictMono_succ le)
        have := pos i
        unfold t
        omega
      have dt : 0<volume t := by
        have a := volume_scale k
        have u := Nat.mul_pos (Nat.factorial_pos (n+1)) d
        rw [a,base_peel h e] at u
        exact Nat.pos_of_mul_pos_left u
      have low : n+1 ≤ volume t := by
        by_contra bad
        rcases ih ht dt (by omega) with ok|g
        · apply diff
          intro i
          cases i using Fin.cases with
          | zero => exact e
          | succ j =>
            have r := ok j
            have := pos j
            unfold t at r
            rw [Fin.val_succ]
            omega
        · omega
      have g := last_skip h e diff low hi
      exact ⟨g.1,Or.inr g.2⟩
    have g := first_skip h e d hi
    exact ⟨g.1,Or.inl g.2⟩

end WordBases.Pieces.WindowPoly
