module
public import WordBases.LightObstruction

/-! Count a cell's entire length at its cut. The resulting integer error has zero sum across each complete cell. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {x y : Fin (k+1) → ℕ}

def cells (x y : Fin (k+1) → ℕ) (j : ℕ) : ℕ :=
  ∑ i, if x i=j then lengthAt y i else 0

def err (x y : Fin (k+1) → ℕ) (j : ℕ) : ℤ := (cells x y j:ℤ)-1

theorem cells_at (h : Chain 1 (n+1) x y) (i) :
    cells x y (x i)=lengthAt y i := by
  have mt := (info h).1.injective
  simp [cells,mt.eq_iff]

theorem cells_miss (miss : ∀ i, x i≠j) : cells x y j=0 := by simp [cells,miss]

theorem gap_pos (h : Chain 1 (n+1) x y) (i) : 0<lengthAt y i := by
  have z := mem_Ico.mp ((info h).2.2.2.2 i)
  exact Nat.sub_pos_of_lt (z.1.trans_lt z.2)

theorem lengths (h : Chain 1 (n+1) x y) (i : Fin (k+1)) :
    (∑ l, if l ≤ i then lengthAt y l else 0)=y i := by
  induction i using Fin.induction with
  | zero => simp [lengthAt,prev]
  | succ i ih =>
    have e (l : Fin (k+1)) :
        (if l ≤ i.succ then lengthAt y l else 0) =
        (if l ≤ i.castSucc then lengthAt y l else 0)+(if l=i.succ then lengthAt y l else 0) := by
      simp only [Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      split_ifs <;> omega
    simp_rw [e]
    rw [sum_add_distrib,ih,sum_ite_eq',ite_eq_left (mem_univ _)]
    have m := (info h).2.1 (Fin.castSucc_lt_succ (i:=i))
    simp only [lengthAt,prev,Fin.cons_succ]
    omega

theorem total (h : Chain 1 (n+1) x y) :
    (∑ i, lengthAt y i)=y (Fin.last k) := by
  simpa only [Fin.le_last,ite_true] using lengths h (Fin.last k)

theorem up_to (x y : Fin (k+1) → ℕ) (r : ℕ) :
    (∑ j ∈ range r, cells x y j)=∑ i, if x i < r then lengthAt y i else 0 := by
  unfold cells
  rw [sum_comm]
  simp only [sum_ite_eq,mem_range]

theorem all_cells (h : Chain 1 (n+1) x y) :
    (∑ j ∈ range (n+1), cells x y j)=y (Fin.last k) := by
  have cap (i) := (h.sep i).trans_le (h.high i)
  rw [up_to]
  simp only [cap,ite_true,total h]

theorem whole_prefix (h : Chain 1 (n+1) x y) (zero : err x y j=0) :
    (∑ r ∈ range (j+1), err x y r)=0 := by
  have one : cells x y j=1 := by unfold err at zero;omega
  obtain ⟨i,eq⟩ : ∃ i, x i=j := by
    by_contra! miss
    rw [cells_miss miss] at one
    contradiction
  subst j
  rw [cells_at h] at one
  have last : y i=x i+1 := by
    have t := mem_Ico.mp ((info h).2.2.2.2 i)
    unfold lengthAt at one
    omega
  have c : (∑ r ∈ range (x i+1), cells x y r)=x i+1 := by
    rw [up_to,← last,← lengths h i]
    apply sum_congr rfl
    intro l _
    have e : x l < (∑ z, if z ≤ i then lengthAt y z else 0) ↔ l ≤ i := by
      rw [lengths h i,last,Nat.lt_succ_iff]
      exact (info h).1.le_iff_le
    simp only [e]
  unfold err
  rw [sum_sub_distrib,← Nat.cast_sum,c]
  simp

theorem at_end (h : Chain 1 (n+1) x y) (last : err x y n≠ -1) :
    (∑ r ∈ range (n+1), err x y r)=0 := by
  obtain ⟨i,eq⟩ : ∃ i, x i=n := by
    by_contra! miss
    exact last (by simp [err,cells_miss miss])
  have hi : y (Fin.last k)=n+1 := by
    have a := (info h).2.1.monotone (Fin.le_last i)
    have b := h.sep i
    have c := h.high (Fin.last k)
    omega
  unfold err
  rw [sum_sub_distrib,← Nat.cast_sum,all_cells h,hi]
  simp

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
