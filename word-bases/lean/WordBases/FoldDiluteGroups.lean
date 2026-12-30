module
public import WordBases.FoldDiluteMonotone
public import WordBases.FoldEndsCrossing

/-! Class maxima by number of occupied sites, with no truncation of the admissible vectors. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open Moment

def Wins (n : ℕ) (z : ℝ) (r : ℕ) : Prop :=
  ∃ ls : List ℕ, ls.length=n ∧ mass z ls=peak z n ∧ occupied ls=r+1

def Only (n : ℕ) (z : ℝ) (r : ℕ) : Prop :=
  ∀ ls : List ℕ, ls.length=n → mass z ls=peak z n → occupied ls=r+1

theorem Only.wins (h : Only n z r) (hz : 0 < z) : Wins n z r := by
  obtain ⟨ls,a,b⟩ := (peak_spec hz n).2.2
  exact ⟨ls,a,b,h _ a b⟩

theorem Only.unique (h : Only n z r) (a : Wins n z k) : k=r := by
  obtain ⟨ls,g,p,e⟩ := a
  have := h _ g p
  omega

theorem Wins.ordered (h : Small B n x) (hn : 2 ≤ n) (a : Wins n x r)
    (b : Wins n y k) (p : x < y) : r ≤ k := by
  obtain ⟨u,l,e,f⟩ := a
  obtain ⟨v,g,q,r⟩ := b
  have := monotone_support h hn p l g e q
  omega

def group (n r : ℕ) := {ls ∈ box (2*n) n | occupied ls=r+1}

theorem member (hz : 0 < z) (g : ls.length=n) (e : mass z ls=peak z n)
    (p : occupied ls=r+1) : ls ∈ group n r := by
  have s : ls.sum=2*ls.length := by
    by_contra bad
    exact (peak_spec hz n).1.ne ((mass_invalid z ls bad).symm.trans e)
  exact mem_filter.mpr ⟨by simpa only [g] using mem_box ls s.le,p⟩

theorem Wins.nonempty (h : Wins n z r) (hz : 0 < z) : (group n r).Nonempty := by
  obtain ⟨ls,g,e,p⟩ := h
  exact ⟨ls,member hz g e p⟩

def bestAt (n r : ℕ) (z : ℝ) :=
  if h : (group n r).Nonempty then mass z (exists_max_image _ (mass z) h).choose else 0

theorem bestAt_spec (h : (group n r).Nonempty) (z : ℝ) :
    (∀ ls ∈ group n r, mass z ls ≤ bestAt n r z) ∧
    ∃ ls ∈ group n r, mass z ls=bestAt n r z := by
  rw [bestAt,dite_eq_left h]
  obtain ⟨a,b⟩ := (exists_max_image _ (mass z) h).choose_spec
  exact ⟨b,_,a,rfl⟩

theorem bestAt_le (hz : 0 < z) (n r : ℕ) : bestAt n r z ≤ peak z n := by
  by_cases h : (group n r).Nonempty
  · obtain ⟨ls,q,e⟩ := (bestAt_spec h z).2
    exact e.ge.trans ((peak_spec hz n).2.1 _ (box_length (mem_filter.mp q).1))
  rw [bestAt,dite_eq_right h]
  exact (peak_spec hz n).1.le

theorem wins_iff (hz : 0 < z) : Wins n z r ↔ bestAt n r z=peak z n := by
  constructor
  · intro h
    have t := (bestAt_spec (h.nonempty hz) z).1
    obtain ⟨ls,g,e,p⟩ := h
    exact le_antisymm (bestAt_le hz n r) (e.ge.trans (t _ (member hz g e p)))
  intro e
  by_cases h : (group n r).Nonempty
  · obtain ⟨ls,q,a⟩ := (bestAt_spec h z).2
    obtain ⟨b,c⟩ := mem_filter.mp q
    exact ⟨ls,box_length b,a.trans e,c⟩
  rw [bestAt,dite_eq_right h] at e
  exact ((peak_spec hz n).1.ne e).elim

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
