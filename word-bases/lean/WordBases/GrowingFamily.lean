module
public import WordBases.StableFactors
public import WordBases.NineExact

/-! An unconditional infinite family with exactly one extra solution.
The converse in SmallChanges uses an explicit whole-piece hypothesis. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {n s : ℕ} {c : Fin n → ℕ}

/-- Profiles with at most eight solutions initially that gain at least one. -/
def growing (n : ℕ) := {c ∈ Profiles.allowed n | (single 0 c).ncard≤8 ∧
    ∃ m, (single 0 c).ncard < (single m c).ncard}

def extensions (s : ℕ) := joinLists Eight.profile '' uniqueLists 0 s

theorem extension_counts {d : Fin (8+s) → ℕ} (h : d ∈ extensions s) :
    d ∈ Profiles.allowed (8+s) ∧ (single 0 d).ncard=8 ∧ ∀ m, (single (m+1) d).ncard=9 := by
  obtain ⟨b,⟨ok,u⟩,rfl⟩ := h
  rw [Profiles.actual_eq] at ok
  have g (m : ℕ) : (single m (joinLists Eight.profile b)).ncard =
      (single m Eight.profile).ncard := by
    rw [single_product _ (fun i => (Eight.feasible.2 i).2),
      (single_unique_all 0 (m+8) ok.2).mp u,mul_one]
  exact ⟨join_allowed Eight.feasible ok,(g _).trans Eight.exactly_eight,
    fun m => (g _).trans (Nine.exactly_nine m)⟩

theorem extensions_grow (s : ℕ) : extensions s ⊆ growing (8+s) := by
  intro d hd
  obtain ⟨ok,u,v⟩ := extension_counts hd
  exact ⟨ok,u.le,1,by rw [u,v];decide⟩

theorem extension_card (s : ℕ) : (extensions s).ncard = 2^(s-1) := by
  have inj : Function.Injective (joinLists Eight.profile (s:=s)) := by
    intro b d h
    exact (Prod.mk.inj (show (Eight.profile,b)=(Eight.profile,d) from combine_injective h)).2
  rw [extensions,inj.injOn.ncard_image]
  cases s with
  | succ s => exact unique_count 0 s
  | zero =>
    have e : uniqueLists 0 0={fun _ => 0} := by
      rw [uniqueLists,Profiles.actual_eq]
      ext d
      constructor
      · intro _
        exact Set.mem_singleton_iff.mpr (funext fun i => Fin.elim0 i)
      intro _
      have a : d ∈ Profiles.allowed 0 :=
        ⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
      exact ⟨a,(single_unique_iff 0 a.2).mpr (fun i => Fin.elim0 i)⟩
    rw [e,Set.ncard_singleton]
    rfl

theorem many_growing (s : ℕ) : 2^(s-1) ≤ (growing (8+s)).ncard := by
  rw [← extension_card]
  exact Set.ncard_le_ncard (extensions_grow s)
    ((allowed_finite _).subset fun _ h => h.1)

theorem extension_lifts {d : Fin (8+s) → ℕ} (h : d ∈ extensions s) (m : ℕ) :
    single (m+1) d = (up^[m]) '' single 1 d := by
  obtain ⟨ok,_,all⟩ := extension_counts h
  rw [Nat.add_comm m 1]
  apply Nine.lift_from_cap ok
  intro t
  rw [Nat.add_comm 1 t,all,all 0]

end WordBases.Pieces.WindowPoly
