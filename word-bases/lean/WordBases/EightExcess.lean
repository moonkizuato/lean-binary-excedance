module
public import WordBases.TerminalSets

/-! Complete local totals through height seven and exact propagation of
any excess at arity four. No all-length four-word upper bound is assumed. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs RisingRows Finset Window
variable {j L : ℕ}

theorem base_upper (a : cleared=true) (b : checkedMix=true) (L : ℕ) :
    choices 3 L ≤ 15 := by
  let f := fun S : Finset ℕ => S.image (fun x => appendOnes x 3)
  have eq : bounded 3 (same 3) L ⊆ f '' uniformBases 3 := by
    rintro S ⟨⟨W,d,w,rfl⟩,_⟩
    obtain ⟨X,u,v,rfl⟩ := strip_triple a (j:=3) le_rfl W w d
    exact ⟨codes X,⟨X,u,v,rfl⟩,by simp [f,codes,image_image,Function.comp_def]⟩
  have mx : bounded 3 (lower 3) L ⊆ (↑(pool eightRows) : Set (Finset ℕ)) := by
    rintro S ⟨⟨W,d,w,rfl⟩,_⟩
    apply eight_only b W _ d
    intro i
    rw [w]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl
  have fin : (uniformBases 3).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [uniform_three]; decide)
  have u := (Set.ncard_le_ncard eq (fin.image f)).trans (Set.ncard_image_le (f:=f) fin)
  have v := Set.ncard_le_ncard mx (finite_toSet _)
  rw [uniform_three] at u
  rw [Set.ncard_coe_finset,show (pool eightRows).card=8 by decide +kernel] at v
  exact Nat.add_le_add u v

theorem local_counts (a : cleared=true) (b : checkedMix=true) (cert : Descent.Cover)
    (start : 2≤j) (stop : j≤5) (room : j+8≤L) :
    choices j L=15 := by
  apply le_antisymm _ (choices_lower j L start room)
  rcases (show j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with rfl|rfl|rfl|rfl
  · have t (flag : Bool) := enlarge (b:=terminal flag 2) (c:=terminal flag 3)
      (terminal_top flag 2) (terminal_step flag 2) L
    exact le_trans (Nat.add_le_add (t false) (t true)) (base_upper a b (L+1))
  · exact base_upper a b L
  · obtain ⟨k,rfl⟩ : ∃ k, L=k+1 := ⟨L-1,by omega⟩
    exact (choices_step cert (j:=3) (.inl rfl) k).trans_le (base_upper a b k)
  · obtain ⟨k,rfl⟩ : ∃ k, L=k+1+1 := ⟨L-2,by omega⟩
    exact (choices_step cert (j:=4) (.inr rfl) (k+1)).trans_le
      ((choices_step cert (j:=3) (.inl rfl) k).trans_le (base_upper a b k))

theorem exact_terminals (a : cleared=true) (b : checkedMix=true) (cert : Descent.Cover)
    (start : 2≤j) (stop : j≤5) (room : j+8≤L) :
    (bounded j (same j) L).ncard=7 ∧ (bounded j (lower j) L).ncard=8 :=
  (choices_iff start room).mp (local_counts a b cert start stop room)

theorem eight_excess (a : cleared=true) (b : checkedMix=true) (cert : Descent.Cover)
    (room : 13≤L) (δ : ℕ) (four : (visible 4 L).ncard=130+δ) :
    (visible 5 L).ncard=176+δ ∧ (visible 6 L).ncard=546+2*δ ∧
    (visible 7 L).ncard=2672+18*δ ∧ (visible 8 L).ncard=5858+35*δ := by
  have local15 (k : ℕ) (u : 2≤k) (v : k≤5) :=
    local_counts (L:=L) a b cert u v (by omega)
  obtain ⟨x,y,z⟩ := excess_counts (by omega)
    (local15 2 le_rfl (by decide)) (local15 3 (by decide) (by decide))
    (local15 4 (by decide) (by decide)) δ four
  refine ⟨x,y,z,?_⟩
  have f := exact_step 3 L (by omega)
  norm_num only [Nat.reduceAdd] at f
  rw [x,y,z,local15 5 (by decide) le_rfl] at f
  omega

end WordBases.Pieces
