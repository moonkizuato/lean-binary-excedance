module

public import WordBases.Triples
public import WordBases.Four
public import WordBases.Uniform

/-! Extracting the single-weight catalogues. -/
@[expose] public section
namespace WordBases
open SequenceProofs

def level3 : List Triple :=
  catalogue.filter fun t => decide (wt t.1 = 2 ∧ wt t.2.1 = 2 ∧ wt t.2.2 = 2)

theorem level3_count : level3.length = 7 ∧
    (level3.map (fun t => ({t.1,t.2.1,t.2.2} : Finset ℕ))).Nodup := by decide +kernel

theorem level3_iff (W : Fin 3 → ℕ) :
    Sharp.IsUnitFamily W ∧ (∀ i, wt (W i) = 2) ↔
      InSomeOrder (fun x y z => (x,y,z) ∈ level3) (W 0) (W 1) (W 2) := by
  have e : (∀ i, wt (W i) = 2) ↔ wt (W 0) = 2 ∧ wt (W 1) = 2 ∧ wt (W 2) = 2 := by
    refine ⟨fun h => ⟨h _,h _,h _⟩, ?_⟩
    rintro ⟨a,b,c⟩ i
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hi with h|h|h <;> rw [h] <;> assumption
  rw [three_iff,e]
  simp only [InSomeOrder,level3,List.mem_filter,decide_eq_true_eq,listed]
  tauto

def level4 : List Four :=
  examples4.filter fun q => decide (∀ i, wt (family4 q i) = 3)

set_option maxHeartbeats 2000000 in
theorem level4_count : level4.length = 21 ∧
    (level4.map (fun q => codes (family4 q))).Nodup := by decide +kernel

theorem level4_basis {q : Four} (h : q ∈ level4) : codes (family4 q) ∈ uniformBases 4 := by
  obtain ⟨a,b⟩ := List.mem_filter.mp h
  exact ⟨_,examples4_unit a,of_decide_eq_true b,rfl⟩

theorem uniform_minimum {n : ℕ} {W : Fin (n+1) → ℕ} (hw : ∀ i, wt (W i) = n) :
    Sharp.G W = (Sharp.minimum (n+1) n : ℤ) ↔ Sharp.IsUnitFamily W :=
  Sharp.equality_edge (fun i => (hw i).le)

theorem uniform_minimizers {n : ℕ} (hn : 5 ≤ n) :
    {S | ∃ W : Fin n → ℕ, S = codes W ∧ (∀ i, wt (W i) = n-1) ∧
      Sharp.G W = (Sharp.minimum n (n-1) : ℤ)}.Infinite := by
  cases n with
  | zero => omega
  | succ n =>
    apply Set.Infinite.mono _ (uniform_infinite hn)
    rintro _ ⟨W,h,hw,rfl⟩
    exact ⟨W,rfl,hw,(uniform_minimum hw).mpr h⟩

end WordBases
