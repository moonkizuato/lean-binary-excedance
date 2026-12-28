module
public import WordBases.Inherited

/-! The remaining first-gap alternative would force at least two
extra catalogued sets and a strict increase of the exponential rate. -/
@[expose] public section
namespace WordBases.Pieces
open Window Window.Head SequenceProofs RisingRows Runs Finset
variable {j s r h m n L x y : ℕ}

theorem two_new (start : 2≤j) (space : j+8≤L) (ne : x≠y)
    (sx : trail x<j) (sy : trail y<j)
    (wx : wt x=j+2) (wy : wt y=j+2) (wm : wt m=j+2) (wn : wt n=j+2)
    (dx : minor (j+2) x m n ^2=1) (dy : minor (j+2) y m n ^2=1)
    (hx : x<L) (hy : y<L) (hm : m<L) (hn : n<L) :
    9≤(bounded j (same j) L).ncard ∧ 17≤choices j L := by
  let S := inherited j L
  have a : trio x m n∉S := fun p => (not_le.mpr sx) (p.2 x (by simp [trio]))
  have b : trio y m n∉S := fun p => (not_le.mpr sy) (p.2 y (by simp [trio]))
  have c : trio x m n∉insert (trio y m n) S := by
    simp only [Set.mem_insert_iff,not_or]
    exact ⟨different ne dx,a⟩
  have inc : insert (trio x m n) (insert (trio y m n) S) ⊆ bounded j (same j) L := by
    intro T h
    rcases h with rfl|rfl|p
    · exact trio_mem wx wm wn dx hx hm hn
    · exact trio_mem wy wm wn dy hy hm hn
    · exact p.1
  have p := Set.ncard_le_ncard inc (bounded_finite _ _ _)
  have f : S.Finite := inherited_finite _ _
  rw [Set.ncard_insert_of_notMem c (f.insert _),Set.ncard_insert_of_notMem b f] at p
  have lo : 7≤S.ncard := inherited_count j space
  have mixed := (eight_local (m:=j) (by omega)).trans (local_mono (M:=L) (by omega))
  unfold choices
  omega

def Later (h s r m n : ℕ) : Prop :=
  r < 2^s ∧ (s=0 ∨ 2^s ≤ 2*r) ∧ wt r+1=h ∧ wt m=h ∧ wt n=h ∧
  1 ∈ validGaps h s r m n ∧ 2 ∈ validGaps h s r m n

theorem Later.extra (happens : Later h s r m n) :
    ∃ j L, j+2=h ∧ 2≤j ∧ j+8≤L ∧ 9≤(bounded j (same j) L).ncard ∧ 17≤choices j L := by
  obtain ⟨bound,width,wr,wm,wn,p,q⟩ := happens
  have f := later_twin_prefix bound width wr wm wn p q
  have g := (spaced_second_pair bound width wr wm wn p q).2
  obtain ⟨j,rfl⟩ : ∃ j, h=j+2 := ⟨h-2,by omega⟩
  let x := stretch s r 1
  let y := stretch s r 2
  have ne : x≠y := by
    have z := Nat.two_pow_pos s
    unfold x y stretch
    norm_num
  let L := x+y+m+n+j+8
  have wx : wt x=j+2 := (stretch_weight bound 1).trans wr
  have wy : wt y=j+2 := (stretch_weight bound 2).trans wr
  have l : j+8≤L := by unfold L;omega
  exact ⟨j,L,rfl,by omega,l,two_new (by omega) l ne (early_break f wr 1) (early_break f wr 2)
    wx wy wm wn p q (by unfold L;omega) (by unfold L;omega)
    (by unfold L;omega) (by unfold L;omega)⟩

theorem Later.growth (happens : Later h s r m n) (K : ℕ) :
    ∃ N, ∀ t≥N, 309^t*K<100^t*diagonal t := by
  obtain ⟨j,L,_,start,_,_,c⟩ := happens.extra
  apply dominates (by decide) (by decide)
  intro a
  have := a j start L
  norm_num at this
  omega

end WordBases.Pieces
