module
public import WordBases.FoldOrbitSelect

/-! Equality at an integer cut is necessary and sufficient for two different maximizers in the four-site regime. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def Best (n : ℕ) (z : ℝ) (ls : List ℕ) : Prop :=
  ls.length=n ∧ mass z ls=peak z n

def Multiple (n : ℕ) (z : ℝ) : Prop :=
  ∃ ls ys, Best n z ls ∧ Best n z ys ∧ ls ≠ ys

theorem option_inj (n : ℕ) (e : option n a=option n b) : a=b := by
  exact (List.cons.inj e).1

theorem best (p : Zone n z) (g : Only n z 3) :
    Best n z ls ↔ ∃ a, Pick n z a ∧ ls=option n a := by
  constructor
  · exact fun h => (winners p g h.1).mp h.2
  rintro ⟨a,h,rfl⟩
  obtain ⟨l,_,t⟩ := chosen p (g.wins p.pos) h
  exact ⟨l,t⟩

theorem pick_adjacent :
    Pick n z a ∧ Pick n z (a+1) ↔ cut n z=(a:ℝ) := by
  unfold Pick
  rw [Nat.cast_add,Nat.cast_one]
  exact ⟨fun g => le_antisymm g.1.1 (le_of_add_le_add_right g.2.2),
    fun f => by rw [f];constructor <;> constructor <;> linarith⟩

theorem two_picks (l : Pick n z a) (r : Pick n z b) (e : a < b) :
    cut n z=(a:ℝ) ∧ b=a+1 := by
  have j : (a:ℝ)+1 ≤ b := by exact_mod_cast e
  have f : cut n z=(a:ℝ) := le_antisymm l.1 (by linarith only [j,r.2])
  exact ⟨f,by exact_mod_cast (show (b:ℝ)=a+1 by linarith only [j,r.2,f])⟩

theorem multiple (p : Zone n z) (g : Only n z 3) :
    Multiple n z ↔ ∃ a : ℕ, cut n z=(a:ℝ) := by
  constructor
  · rintro ⟨ls,ys,l,r,e⟩
    obtain ⟨a,i,rfl⟩ := (best p g).mp l
    obtain ⟨b,j,rfl⟩ := (best p g).mp r
    rcases lt_trichotomy a b with h|h|h
    · exact ⟨a,(two_picks i j h).1⟩
    · exact (e (by rw [h])).elim
    exact ⟨b,(two_picks j i h).1⟩
  rintro ⟨a,h⟩
  obtain ⟨i,j⟩ := pick_adjacent.mpr h
  exact ⟨_,_,(best p g).mpr ⟨a,i,rfl⟩,(best p g).mpr ⟨a+1,j,rfl⟩,
    fun f => (Nat.ne_of_lt (Nat.lt_succ_self a)) (option_inj n f)⟩

theorem two (p : Zone n z) (g : Only n z 3) (e : cut n z=(a:ℝ)) :
    Best n z ls ↔ ls=option n a ∨ ls=option n (a+1) := by
  rw [best p g]
  obtain ⟨i,j⟩ := pick_adjacent.mpr e
  constructor
  · rintro ⟨b,w,rfl⟩
    rcases lt_trichotomy a b with h|h|h
    · exact Or.inr (by rw [(two_picks i w h).2])
    · exact Or.inl (by rw [h])
    exact ((Nat.cast_lt.mpr h : (b:ℝ) < a).not_ge (e ▸ w.1)).elim
  rintro (rfl|rfl)
  · exact ⟨a,i,rfl⟩
  exact ⟨a+1,j,rfl⟩

theorem one (p : Zone n z) (g : Only n z 3)
    (l : cut n z < (a:ℝ)) (r : (a:ℝ) < cut n z+1) :
    Best n z ls ↔ ls=option n a := by
  rw [best p g]
  constructor
  · rintro ⟨b,w,rfl⟩
    have t : a=b := by
      rcases lt_trichotomy a b with h|h|h
      · have s : (a:ℝ)+1 ≤ b := by exact_mod_cast h
        linarith only [s,l,w.2]
      · exact h
      have s : (b:ℝ)+1 ≤ a := by exact_mod_cast h
      linarith only [s,r,w.1]
    rw [t]
  exact fun e => ⟨a,⟨l.le,r.le⟩,e⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
