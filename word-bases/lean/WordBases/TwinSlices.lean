module
public import WordBases.TwinHeads

/-! Split at the first fixed position, including the possibility of an
empty suffix. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {n r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ}

def combineLists (p : (Fin r → ℕ) × (Fin s → ℕ)) := joinLists p.1 p.2

theorem combine_injective : Function.Injective (combineLists (r:=r) (s:=s)) := by
  rintro ⟨a,b⟩ ⟨A,B⟩ eq
  change joinLists a b=joinLists A B at eq
  apply Prod.ext
  · funext i
    have := congrFun eq (i.castAdd s)
    simpa only [joinLists,Fin.append_left] using this
  funext j
  have := congrFun eq (Fin.natAdd r j)
  simpa only [joinLists,Fin.append_right,raised,Nat.add_right_inj] using this

theorem join_allowed (x : a ∈ Profiles.allowed r) (y : b ∈ Profiles.allowed s) :
    joinLists a b ∈ Profiles.allowed (r+s) := by
  constructor
  · intro i j le
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [joinLists,Fin.append_left,Fin.append_right,raised,Fin.le_def,
        Fin.val_castAdd,Fin.val_natAdd] at le ⊢
    · exact x.1 le
    · rename_i i j
      have := x.2 i
      omega
    · omega
    · apply Nat.add_le_add_left
      exact y.1 (Fin.le_def.mpr (by omega))
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [joinLists,Fin.append_left,Fin.val_castAdd]
    have := x.2 i
    omega
  | right i =>
    rw [joinLists,Fin.append_right,Fin.val_natAdd,raised]
    have := y.2 i
    omega

def FirstCut (c : Fin n → ℕ) (k : ℕ) :=
  (∀ i, i.val=k → c i=k) ∧ ∀ i, i.val<k → i.val<c i

def sliceTwo (n k : ℕ) := {c ∈ twoLists 0 n | FirstCut c k}

theorem first_join {a : Fin (r+1) → ℕ} (x : a ∈ Profiles.allowed (r+1)) :
    FirstCut (joinLists a b) r ↔ Whole a := by
  constructor
  · intro h i low
    have e := h.2 (i.castAdd s) (by rw [Fin.val_castAdd];omega)
    rwa [joinLists,Fin.append_left,Fin.val_castAdd] at e
  intro h
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.val_castAdd,joinLists,Fin.append_left]
      have := x.2 i
      omega
    | right j => rw [Fin.val_natAdd];omega
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.val_castAdd,joinLists,Fin.append_left]
    exact fun g => h i (by omega)
  | right j => rw [Fin.val_natAdd];omega

def headPairs (r s : ℕ) :=
  (firstHeads (r+1) 1 ×ˢ twoLists 0 s) ∪
  (firstHeads (r+1) 2 ×ˢ uniqueLists 0 s)

theorem slice_eq (r s : ℕ) :
    sliceTwo (r+1+s) r = combineLists '' headPairs r s := by
  ext c
  constructor
  · rintro ⟨⟨ok,t⟩,h⟩
    have cut (i : Fin (r+1+s)) (le : i.val<r+1) : c i<r+1 := by
      let j : Fin (r+1+s) := ⟨r,by omega⟩
      have u := h.1 j rfl
      have w := ok.1 (show i ≤ j from Fin.le_def.mpr (by change i.val≤r;omega))
      omega
    obtain ⟨A,oa,B,ob,rfl⟩ := split_lists ok cut
    have g := (first_join oa).mp h
    refine ⟨(A,B),?_,rfl⟩
    rw [single_product 0 (fun i => (oa.2 i).2)] at t
    rcases factors_two t with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inl ⟨⟨oa,g,x⟩,ob,(single_two_all _ 0 ob).mp y⟩
    exact Or.inr ⟨⟨oa,g,x⟩,by rwa [Profiles.actual_eq],(single_unique_all _ 0 ob.2).mp y⟩
  rintro ⟨⟨A,B⟩,u,rfl⟩
  change joinLists A B ∈ _
  rcases u with ⟨⟨oa,g,x⟩,ob,y⟩|⟨⟨oa,g,x⟩,ob,y⟩
  · refine ⟨⟨join_allowed oa ob,?_⟩,(first_join oa).mpr g⟩
    rw [single_product _ (fun i => (oa.2 i).2),x,one_mul]
    exact (single_two_all 0 _ ob).mp y
  rw [Profiles.actual_eq] at ob
  refine ⟨⟨join_allowed oa ob,?_⟩,(first_join oa).mpr g⟩
  rw [single_product _ (fun i => (oa.2 i).2),x,(single_unique_all 0 _ ob.2).mp y,mul_one]

theorem slice_card (n r s : ℕ) (e : r+1+s=n) :
    (sliceTwo n r).ncard = (twoLists 0 s).ncard +
      (if 3≤r then (uniqueLists 0 s).ncard else 0) := by
  subst n
  have dis : Disjoint (firstHeads (r+1) 1 ×ˢ twoLists 0 s)
      (firstHeads (r+1) 2 ×ˢ uniqueLists 0 s) := by
    rw [Set.disjoint_left]
    rintro ⟨_,_⟩ ⟨⟨_,_,x⟩,_⟩ ⟨⟨_,_,y⟩,_⟩
    omega
  rw [slice_eq,combine_injective.injOn.ncard_image,headPairs,
    Set.ncard_union_eq dis ((firstHeads_finite _ _).prod (twoLists_finite _ _))
      ((firstHeads_finite _ _).prod (uniqueLists_finite _ _)),
    Set.ncard_prod,Set.ncard_prod,flat_head,Set.ncard_singleton,twin_head,one_mul]
  split <;> simp

end WordBases.Pieces.WindowPoly
