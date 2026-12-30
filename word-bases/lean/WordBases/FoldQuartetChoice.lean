module
public import WordBases.FoldQuartetAdjacent

/-! The entire four-site competition reduces to two adjacent choices for the common outer gap. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def option (n a : ℕ) := word a (gapSize n a) a
def value (n : ℕ) (z : ℝ) (a : ℕ) := score z a (gapSize n a) a
def Pair (n : ℕ) (z : ℝ) (a : ℕ) : Prop := a=center n z ∨ a=center n z+1

theorem option_data (h : Zone n z) (p : Pair n z a) :
    (option n a).length=n ∧ occupied (option n a)=4 ∧
      mass z (option n a)=z^2*value n z a ∧ value n z a ≤ peak z n/z^2 := by
  obtain ⟨b,c,e⟩ := (slots h).2.2 a p
  exact ⟨(word_length b c b).trans e.symm,word_count b _ b,exact_mass z b c b,
    lower_score h.pos b c b e⟩

theorem adjacent (h : Zone n z) (ha : 0 < a) (e : n=a+b+a+1)
    (win : peak z n/z^2=score z a b a) : Pair n z a := by
  let r := center n z
  obtain ⟨l,u⟩ := center_bracket h
  by_contra bad
  unfold Pair at bad
  rcases lt_or_ge a (center n z) with g|g
  · obtain ⟨y,w,k⟩ := (slots h).2.2 r (Or.inl rfl)
    exact (below h ha e k l g).not_ge ((lower_score h.pos y w y k).trans_eq win)
  obtain ⟨y,w,k⟩ := (slots h).2.2 (r+1) (Or.inr rfl)
  have t : mid n z ≤ rate z (r+1) := by rw [next_rate];exact u.le
  exact (above h e k t (by unfold r;omega)).not_ge ((lower_score h.pos y w y k).trans_eq win)

theorem four_exact (h : Zone n z) (len : ls.length=n) (o : occupied ls=4)
    (win : mass z ls=peak z n) :
    ∃ a : ℕ, Pair n z a ∧ ls=option n a ∧ peak z n/z^2=value n z a := by
  obtain ⟨a,b,ha,_,e,q,w⟩ := symmetric h len o win
  have g := adjacent h ha e w
  have r : b=gapSize n a := by unfold gapSize;omega
  rw [r] at q w
  exact ⟨a,g,q,w⟩

def four (n : ℕ) (z : ℝ) :=
  max (value n z (center n z)) (value n z (center n z+1))

theorem four_le (h : Zone n z) : four n z ≤ peak z n/z^2 :=
  max_le (option_data h (Or.inl rfl : Pair n z (center n z))).2.2.2
    (option_data h (Or.inr rfl : Pair n z (center n z+1))).2.2.2

theorem value_le (p : Pair n z a) : value n z a ≤ four n z := by
  rcases p with rfl|rfl
  · exact le_max_left ..
  exact le_max_right ..

theorem four_value (h : Zone n z) (p : Wins n z 3) : peak z n/z^2=four n z := by
  obtain ⟨ls,e,w,o⟩ := p
  obtain ⟨a,g,_,v⟩ := four_exact h e o w
  exact le_antisymm (v.trans_le (value_le g)) (four_le h)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
