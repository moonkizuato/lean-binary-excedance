module
public import WordBases.ThreeCandidates

/-! The two three-solution lists are attained in full. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
variable {m n : ℕ}

theorem triple_bound {α : Type} (x y z : α) : ({x,y,z} : Set α).ncard ≤ 3 := by
  have a := Set.ncard_insert_le y ({z} : Set α)
  rw [Set.ncard_singleton] at a
  exact (Set.ncard_insert_le x _).trans (Nat.succ_le_succ a)

theorem two_crosses {c : Fin n → ℕ} (m : ℕ)
    (ok : ∀ i, i.val≤c i ∧ c i<n) {i j p q : Fin n}
    (u : Cross c i j) (v : Cross c p q) (ne : ¬(i=p ∧ j=q)) :
    3≤(single m c).ncard := by
  have non : ¬ Flat c := fun f => u.2.2.ne' (f _ _ u.1.le u.2.1)
  have lo := two_lower m ok non
  have other : (single m c).ncard≠2 := fun h => ne (only_cross ok h u v)
  omega

theorem mono_three (m n : ℕ) : (single m (monoProfile (n+3))).ncard=3 := by
  apply le_antisymm ((Set.ncard_le_ncard (mono_candidates m n)).trans (triple_bound _ _ _))
  let i : Fin (n+5) := 0
  let j : Fin (n+5) := Fin.succ 0
  apply two_crosses m (mono_bounds (n+3)) (i:=0) (j:=i.succ) (p:=0) (q:=j.succ)
  all_goals
    simp only [i,j,Cross,Fin.lt_def,Fin.ext_iff,monoProfile,Fin.cons_succ,Fin.cons_zero,
      Fin.val_zero,Fin.val_succ]
    omega

theorem double_three (m n : ℕ) : (single m (doubleProfile (n+3))).ncard=3 := by
  apply le_antisymm ((Set.ncard_le_ncard (double_candidates m n)).trans (triple_bound _ _ _))
  let j : Fin (n+4) := 0
  apply two_crosses m (double_bounds (n+3)) (i:=0) (j:=j.succ.succ) (p:=Fin.succ 0) (q:=j.succ.succ)
  all_goals
    simp only [j,Cross,Fin.lt_def,Fin.ext_iff,doubleProfile,Fin.cons_succ,Fin.cons_zero,
      Fin.val_zero,Fin.val_succ]
    omega

theorem mono_list (m n : ℕ) :
    single m (monoProfile (n+3)) =
      {monoSet m n 1,monoSet m n 2,monoSet m n 3} := by
  apply Set.eq_of_subset_of_ncard_le (mono_candidates m n)
  rw [mono_three]
  exact triple_bound _ _ _

theorem double_list (m n : ℕ) :
    single m (doubleProfile (n+3)) =
      {doubleSet m n 1 2,doubleSet m n 1 3,doubleSet m n 2 3} := by
  apply Set.eq_of_subset_of_ncard_le (double_candidates m n)
  rw [double_three]
  exact triple_bound _ _ _

end WordBases.Pieces.WindowPoly
