module
public import WordBases.SingleUnique

/-! The cut positions before the last row are independent binary choices. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {m n : ℕ}

def stops (D : Finset (Fin n)) := insert (Fin.last n) (D.map Fin.castSuccEmb)

def endpoint (D : Finset (Fin n)) (i : Fin (n+1)) : Fin (n+1) :=
  ((stops D).filter (i≤·)).min' ⟨Fin.last n,mem_filter.mpr
    ⟨mem_insert_self _ _,Fin.le_last _⟩⟩

def fromCuts (D : Finset (Fin n)) (i : Fin (n+1)) := (endpoint D i).val

theorem endpoint_spec (D : Finset (Fin n)) (i : Fin (n+1)) :
    endpoint D i ∈ stops D ∧ i ≤ endpoint D i :=
  mem_filter.mp (min'_mem _ _)

theorem endpoint_le {D : Finset (Fin n)} {i j : Fin (n+1)} (hj : j ∈ stops D)
    (lo : i ≤ j) : endpoint D i ≤ j :=
  min'_le _ _ (mem_filter.mpr ⟨hj,lo⟩)

theorem fromCuts_allowed (D : Finset (Fin n)) : fromCuts D ∈ Profiles.allowed (n+1) := by
  constructor
  · intro i j le
    obtain ⟨t,h⟩ := endpoint_spec D j
    exact endpoint_le t (le.trans h)
  exact fun i => ⟨(endpoint_spec D i).2,(endpoint D i).isLt⟩

theorem fromCuts_flat (D : Finset (Fin n)) : Flat (fromCuts D) := by
  intro i j le h
  apply le_antisymm
  · exact endpoint_le (endpoint_spec D i).1 (show j ≤ endpoint D i from h)
  exact (fromCuts_allowed D).1 le

theorem stop_iff (D : Finset (Fin n)) (i : Fin n) :
    i.castSucc ∈ stops D ↔ i ∈ D := by
  rw [stops,mem_insert,or_iff_right (Fin.castSucc_ne_last i),mem_map]
  constructor
  · rintro ⟨j,h,e⟩
    rwa [← Fin.castSucc_injective n e]
  exact fun h => ⟨i,h,rfl⟩

theorem cut_iff (D : Finset (Fin n)) (i : Fin n) :
    i ∈ D ↔ fromCuts D i.castSucc=i.val := by
  rw [← stop_iff]
  constructor
  · intro h
    exact congrArg Fin.val (le_antisymm (endpoint_le h le_rfl) (endpoint_spec D i.castSucc).2)
  intro h
  have e : endpoint D i.castSucc=i.castSucc := Fin.ext h
  rw [← e]
  exact (endpoint_spec D _).1

theorem fromCuts_injective : Function.Injective (fromCuts (n:=n)) := by
  intro D E h
  ext i
  rw [cut_iff,cut_iff,h]

theorem fromCuts_complete {c : Fin (n+1) → ℕ} (a : c ∈ Profiles.allowed (n+1))
    (f : Flat c) : ∃ D, fromCuts D=c := by
  let D := univ.filter (fun i : Fin n => c i.castSucc=i.val)
  have fixed (j : Fin (n+1)) : j ∈ stops D ↔ c j=j.val := by
    cases j using Fin.lastCases with
    | last =>
      have g := a.2 (Fin.last n)
      rw [Fin.val_last] at g ⊢
      exact iff_of_true (mem_insert_self _ _) (by omega)
    | cast j => simp only [stop_iff,D,mem_filter,mem_univ,true_and,Fin.val_castSucc]
  refine ⟨D,?_⟩
  funext i
  let j : Fin (n+1) := ⟨c i,(a.2 i).2⟩
  have ij : i≤j := (a.2 i).1
  have endj : j ∈ stops D := (fixed j).mpr (f i j ij le_rfl)
  have h : endpoint D i ≤ j := endpoint_le endj ij
  obtain ⟨u,v⟩ := endpoint_spec D i
  exact ((fixed _).mp u).symm.trans (f i (endpoint D i) v h)

/-- Feasible sorted lists with exactly one unordered solution. -/
def uniqueLists (m n : ℕ) :=
  {c ∈ Profiles.actual n | (single m c).ncard=1}

theorem unique_range (m n : ℕ) :
    uniqueLists m (n+1) = Set.range (fromCuts (n:=n)) := by
  rw [uniqueLists,Profiles.actual_eq]
  ext c
  constructor
  · rintro ⟨h,u⟩
    exact fromCuts_complete h ((single_unique_iff m h.2).mp u)
  · rintro ⟨D,rfl⟩
    have h := fromCuts_allowed D
    exact ⟨h,(single_unique_iff m h.2).mpr (fromCuts_flat D)⟩

theorem unique_count (m n : ℕ) : (uniqueLists m (n+1)).ncard=2^n := by
  rw [unique_range,Set.ncard_range_of_injective fromCuts_injective,Nat.card_eq_fintype_card,
    Fintype.card_finset,Fintype.card_fin]

end WordBases.Pieces.WindowPoly
