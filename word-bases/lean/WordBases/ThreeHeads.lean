module
public import WordBases.SingleThree
public import WordBases.PrimeSlices

/-! Profiling the first piece with exactly three solutions. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset

theorem mono_admissible (n : ℕ) : monoProfile n ∈ Profiles.allowed (n+3) ∧
    Whole (monoProfile n) := by
  refine ⟨⟨?_,mono_bounds _⟩,?_⟩
  · intro i j le
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [monoProfile,Fin.cons_zero,Fin.cons_succ,Fin.le_def,Fin.val_zero,Fin.val_succ]
        at le ⊢ <;> omega
  intro i lo
  cases i using Fin.cases <;>
    simp only [monoProfile,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ] at lo ⊢ <;> omega

private theorem double_value (n : ℕ) (i : Fin (n+3)) :
    doubleProfile n i=if i.val<2 then 2 else n+2 := by
  cases i using Fin.cases with
  | zero => simp [doubleProfile]
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [doubleProfile,Fin.cons_succ,Fin.cons_succ,Fin.val_succ,Fin.val_succ,
        ite_eq_right (by omega)]

theorem double_admissible (n : ℕ) : doubleProfile n ∈ Profiles.allowed (n+3) ∧
    Whole (doubleProfile n) := by
  refine ⟨⟨?_,double_bounds _⟩,?_⟩
  · intro i j le
    rw [double_value,double_value]
    split_ifs <;> omega
  intro i lo
  rw [double_value]
  split <;> omega

theorem three_heads (m n : ℕ) :
    primeHeads 3 m (n+6)={monoProfile (n+3),doubleProfile (n+3)} := by
  ext c
  constructor
  · rintro ⟨⟨ok,t⟩,h⟩
    exact (core_three ok h t).1
  rintro (rfl|rfl)
  · exact ⟨⟨(mono_admissible _).1,mono_three _ _⟩,(mono_admissible _).2⟩
  exact ⟨⟨(double_admissible _).1,double_three _ _⟩,(double_admissible _).2⟩

theorem short_empty {n m : ℕ} (lo : n<6) : exactLists 3 m n=∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro c ⟨ok,h⟩
  have q : ∀ {n : ℕ} {d : Fin n → ℕ}, OneTriple d → 6≤n := by
    intro n d t
    induction t with
    | mono => omega
    | double => omega
    | left _ _ _ ih => omega
    | right _ _ _ ih => omega
  exact not_le.mpr lo (q (oneTriple_of_three ok m h))

theorem three_head_count (m n : ℕ) :
    (primeHeads 3 m (n+1)).ncard=if 5≤n then 2 else 0 := by
  split
  · rename_i big
    obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le big
    rw [Nat.add_comm] at g
    subst n
    rw [three_heads,Set.ncard_pair]
    intro e
    have h := congrFun e (Fin.succ 0)
    simp only [monoProfile,doubleProfile,Fin.cons_succ,Fin.cons_zero] at h
    omega
  rename_i small
  have e : primeHeads 3 m (n+1)=∅ := by
    rw [primeHeads,short_empty (by omega)]
    simp
  rw [e,Set.ncard_empty]

def threeLists (m n : ℕ) := exactLists 3 m n

theorem threeLists_offset (m n : ℕ) : threeLists m n=threeLists 0 n := by
  ext c
  simp only [threeLists,exactLists,Set.mem_ofPred_eq]
  exact and_congr_right fun h => single_three_all m 0 h

theorem three_sum (n : ℕ) :
    (threeLists 0 (n+6)).ncard =
      (∑ j ∈ range (n+6), (threeLists 0 j).ncard) +
      ∑ j ∈ range (n+1), 2*(uniqueLists 0 j).ncard := by
  have eq := prime_sum Nat.prime_three 0 (n+5)
  rw [sum_add_distrib] at eq
  change (threeLists 0 (n+6)).ncard = (∑ k ∈ range (n+6),
    (threeLists (0+(k+1)) (n+5-k)).ncard) + _ at eq
  rw [eq]
  congr 1
  · rw [← sum_range_reflect (fun j => (threeLists 0 j).ncard)]
    exact sum_congr rfl fun j _ => by rw [threeLists_offset (0+(j+1)),show n+6-1=n+5 by omega]
  rw [show n+5+1=5+(n+1) by omega,sum_range_add]
  have e : (∑ j ∈ range 5,
      (primeHeads 3 0 (j+1)).ncard*(uniqueLists 0 (n+5-j)).ncard) = 0 := by
    refine sum_eq_zero fun j h => ?_
    rw [three_head_count,ite_eq_right (not_le.mpr (mem_range.mp h)),zero_mul]
  rw [e,zero_add,← sum_range_reflect (fun j => 2*(uniqueLists 0 j).ncard)]
  refine sum_congr rfl fun j _ => ?_
  rw [three_head_count,ite_eq_left (by omega),show n+5-(5+j)=n+1-1-j by omega]

end WordBases.Pieces.WindowPoly
