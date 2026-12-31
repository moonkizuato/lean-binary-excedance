module
public import WordBases.FoldOrbitCubic

/-! At coexistence of the support sizes there is exactly one four-site vector. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def index (n : ℕ) (z : ℝ) := ⌈cut n z⌉₊

theorem index_pick (h : Zone n z) : Pick n z (index n z) :=
  ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (cut_pos h).le).le⟩

theorem fixed_index (h : Zone n z) (t : four n z=splitValue z n) :
    Pick n z a ↔ a=index n z := by
  have p := index_pick h
  constructor
  · intro k
    rcases lt_trichotomy a (index n z) with e|e|e
    · exact (separate h t _ (two_picks k p e).1).elim
    · exact e
    exact (separate h t _ (two_picks p k e).1).elim
  rintro rfl
  exact p

theorem triple_data (hn : 3 ≤ n) (e : Three n ls) :
    ls.length=n ∧ occupied ls=3 := by
  obtain ⟨a,b,d,_⟩ := halves hn
  rcases e with rfl|rfl
  · exact ⟨(challenger_length a b).trans d,challenger_count a b⟩
  exact ⟨(challenger_length b a).trans (by omega),challenger_count b a⟩

theorem support_tie (h : Zone n z) (t : four n z=splitValue z n) :
    Best n z ls ↔ Three n ls ∨ ls=option n (index n z) := by
  have f : top n z=four n z := max_eq_right t.ge
  constructor
  · rintro ⟨g,q⟩
    rcases (classify h g).mp q with a|⟨a,b,r,e⟩
    · exact Or.inl a.1
    have k := (fixed_index h t).mp ((select h).mp ⟨b,e.trans f⟩)
    exact Or.inr (k ▸ r)
  rintro (g|rfl)
  · have p := (triple_data (show 3 ≤ n by have := h.len;omega) g).1
    exact ⟨p,(classify h p).mpr (Or.inl ⟨g,t.le⟩)⟩
  obtain ⟨l,_,e⟩ := chosen h ((four_iff h).mpr t.ge) (index_pick h)
  exact ⟨l,e⟩

theorem support_unique (h : Zone n z) (t : four n z=splitValue z n) :
    ∃! ls, Best n z ls ∧ occupied ls=4 := by
  have g := (chosen h ((four_iff h).mpr t.ge) (index_pick h)).2.1
  refine ⟨option n (index n z),⟨(support_tie h t).mpr (Or.inr rfl),g⟩,?_⟩
  rintro ys ⟨p,q⟩
  rcases (support_tie h t).mp p with a|a
  · have f := (triple_data (show 3 ≤ n by have := h.len;omega) a).2
    omega
  exact a

def atSecond (n : ℕ) := option n (index n (threshold n 2))

theorem second_winners (h : startN ≤ n) :
    occupied (atSecond n)=4 ∧
      ∀ ls, Best n (threshold n 2) ls ↔ Three n ls ∨ ls=atSecond n := by
  obtain ⟨s,p,_⟩ := second h
  have t := ((tie p).mp s).symm
  exact ⟨(chosen p ((four_iff p).mpr t.ge) (index_pick p)).2.1,fun _ => support_tie p t⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
