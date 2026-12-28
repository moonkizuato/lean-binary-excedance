module
public import WordBases.Persistence

/-! Removing the common length cap by a finite-subcollection argument.
No bound for the longest four-word solution is required. -/
@[expose] public section
namespace WordBases.Pieces
open Multiplicity Finset
variable {m L M N : ℕ} {P : Set (Finset ℕ)}

def allShort (m : ℕ) : Set (Finset ℕ) := {S | ∃ a : Fin m → ℕ, Short a ∧ S ∈ fiber a}

def upto (P : Set (Finset ℕ)) (L : ℕ) := {S ∈ P | ∀ x∈S, x<2^L}

theorem upto_finite (P : Set (Finset ℕ)) (L : ℕ) : (upto P L).Finite := by
  apply (finite_toSet (range (2^L)).powerset).subset
  exact fun _ h => mem_powerset.mpr fun x hx => mem_range.mpr (h.2 x hx)

theorem upto_mono (P : Set (Finset ℕ)) (le : L≤M) : upto P L ⊆ upto P M :=
  fun _ h => ⟨h.1,fun x hx => (h.2 x hx).trans_le (Nat.pow_le_pow_right (by decide) le)⟩

theorem upto_eventually (fin : P.Finite) : ∃ L, ∀ M≥L, upto P M=P := by
  let L := fin.toFinset.sup (fun S => S.sup id)
  refine ⟨L, fun M hm => Set.Subset.antisymm (fun _ p => p.1) ?_⟩
  intro S hs
  refine ⟨hs,fun x hx => ?_⟩
  have le : x ≤ S.sup id := Finset.le_sup (f:=id) hx
  have step : S.sup id ≤ L := Finset.le_sup (f:=fun T : Finset ℕ => T.sup id)
    (fin.mem_toFinset.mpr hs)
  exact lt_of_le_of_lt (le.trans (step.trans hm)) Nat.lt_two_pow_self

theorem finite_of_upto (bound : ∀ L, (upto P L).ncard ≤ N) : P.Finite := by
  by_contra inf
  obtain ⟨Q,sub,fin,card⟩ := Set.Infinite.exists_subset_ncard_eq inf (N+1)
  obtain ⟨L,h⟩ := upto_eventually fin
  have incl : Q ⊆ upto P L := by
    intro S hs
    have q : S∈upto Q L := by rw [h L le_rfl];exact hs
    exact ⟨sub hs,q.2⟩
  have := (Set.ncard_le_ncard incl (upto_finite _ _)).trans (bound L)
  omega

theorem visible_upto (m L : ℕ) : visible m L = upto (allShort m) L := by
  ext S
  constructor
  · rintro ⟨a,_,h,p,q⟩
    exact ⟨⟨a,h,p⟩,q⟩
  · rintro ⟨⟨a,h,p⟩,q⟩
    exact ⟨a,h,h,p,q⟩

theorem allShort_small (small : m≤4) : allShort m = bases m := by
  ext S
  constructor
  · rintro ⟨_,_,⟨X,u,_,rfl⟩⟩
    exact ⟨X,u,rfl⟩
  · rintro ⟨X,u,rfl⟩
    have w := small_visible (L:=(codes X).sup id) small X u (by
      intro i
      have p : X i ∈ codes X := mem_image_of_mem X (mem_univ _)
      exact lt_of_le_of_lt (Finset.le_sup (f:=id) p) Nat.lt_two_pow_self)
    rw [visible_upto] at w
    exact w.1

theorem four_upto (L : ℕ) : visible 4 L = upto (bases 4) L := by
  rw [visible_upto,allShort_small le_rfl]

theorem remove_cap (eventual : ∀ L≥M, (visible m L).ncard=N) :
    (allShort m).Finite ∧ (allShort m).ncard=N := by
  have fin : (allShort m).Finite := by
    apply finite_of_upto (N:=N)
    intro L
    rw [← visible_upto]
    exact (visible_mono m (le_max_left L M)).trans_eq (eventual _ (le_max_right L M))
  obtain ⟨k,h⟩ := upto_eventually fin
  have e := eventual (max k M) (le_max_right _ _)
  rw [visible_upto,h _ (le_max_left _ _)] at e
  exact ⟨fin,e⟩

end WordBases.Pieces
