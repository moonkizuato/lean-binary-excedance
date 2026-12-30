module
public import WordBases.FoldQuartetRanks

/-! An exact maximum and a complete list of equalities throughout the second zone. All ties are retained. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def top (n : ℕ) (z : ℝ) := max (splitValue z n) (four n z)

theorem maximum (h : Zone n z) : peak z n/z^2 = top n z := by
  have hn : 3 ≤ n := by have := h.len;omega
  refine le_antisymm ?_ (max_le (triple_lower h.pos hn) (four_le h))
  obtain ⟨ls,g,p⟩ := (peak_spec h.pos n).2.2
  rcases ranks h g p with a|a
  · exact (triple_exact h.pos (by linarith only [h.low]) hn g a p).2.trans_le (le_max_left ..)
  exact (four_value h ⟨ls,g,p,a⟩).trans_le (le_max_right ..)

def Three (n : ℕ) (ls : List ℕ) : Prop :=
  ls=challenger (SparseEnds.lower n) (higher n) ∨ ls=challenger (higher n) (SparseEnds.lower n)

def ListOfWinners (n : ℕ) (z : ℝ) (ls : List ℕ) : Prop :=
  (Three n ls ∧ four n z ≤ splitValue z n) ∨
    ∃ a : ℕ, Pair n z a ∧ ls=option n a ∧ value n z a=top n z

theorem three_mass (z : ℝ) (hn : 3 ≤ n) (p : Three n ls) :
    mass z ls=z^2*splitValue z n := by
  obtain ⟨a,b,_⟩ := halves hn
  rw [splitValue]
  rcases p with rfl|rfl
  · rw [challenger_mass z a b,mul_assoc]
  rw [challenger_mass z b a,mul_assoc,mul_comm (rate z (higher n))]

theorem classify (h : Zone n z) (g : ls.length=n) :
    mass z ls=peak z n ↔ ListOfWinners n z ls := by
  have hn : 3 ≤ n := by have := h.len;omega
  constructor
  · intro p
    rcases ranks h g p with a|a
    · have u := triple_exact h.pos (by linarith only [h.low]) hn g a p
      exact Or.inl ⟨u.1,(four_le h).trans_eq u.2⟩
    obtain ⟨a,q,r,w⟩ := four_exact h g a p
    exact Or.inr ⟨a,q,r,w.symm.trans (maximum h)⟩
  have p : peak z n=z^2*top n z := by
    rw [← maximum h,mul_div_cancel₀ _ (pow_pos h.pos 2).ne']
  rw [p]
  rintro (⟨f,t⟩|⟨a,q,rfl,e⟩)
  · rw [three_mass z hn f,top,max_eq_left t]
  rw [(option_data h q).2.2.1,e]

theorem three_iff (h : Zone n z) :
    Wins n z 2 ↔ four n z ≤ splitValue z n := by
  have hn : 3 ≤ n := by have := h.len;omega
  constructor
  · rintro ⟨ls,g,p,t⟩
    exact (four_le h).trans_eq (triple_exact h.pos (by linarith only [h.low]) hn g t p).2
  intro f
  obtain ⟨a,b,e,_⟩ := halves hn
  have g := (challenger_length a b).trans e
  exact ⟨_,g,(classify h g).mpr (Or.inl ⟨Or.inl rfl,f⟩),challenger_count a b⟩

theorem four_iff (h : Zone n z) :
    Wins n z 3 ↔ splitValue z n ≤ four n z := by
  have hn : 3 ≤ n := by have := h.len;omega
  constructor
  · intro p
    exact (triple_lower h.pos hn).trans_eq (four_value h p)
  intro f
  have q : ∃ a, Pair n z a ∧ value n z a=four n z := by
    rcases le_total (value n z (center n z)) (value n z (center n z+1)) with a|a
    · exact ⟨_,Or.inr rfl,(max_eq_right a).symm⟩
    exact ⟨_,Or.inl rfl,(max_eq_left a).symm⟩
  obtain ⟨a,w,d⟩ := q
  obtain ⟨g,o,_⟩ := option_data h w
  exact ⟨_,g,(classify h g).mpr (Or.inr ⟨a,w,rfl,d.trans (max_eq_right f).symm⟩),o⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
