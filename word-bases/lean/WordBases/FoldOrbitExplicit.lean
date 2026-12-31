module
public import WordBases.FoldOrbitSchedule

/-! A noniterative formula for each labeled transition, including the choice of the square root. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def move (n a : ℕ) :=
  6/(root 2 (discriminant n a:ℝ)+2*((n:ℝ)-1-4*a))

theorem radical_pos (h : Zone n z) (e : cut n z=(a:ℝ)) : 0 < radical n a z := by
  obtain ⟨i,j,f⟩ := ((slots h).2.2 a (Or.inl (tie_center h e)))
  have t : (a:ℝ)+2 ≤ n := by exact_mod_cast (show a+2 ≤ n by omega)
  linarith only [t,(radical_between h e).1]

theorem formula (h : Zone n z) (e : cut n z=(a:ℝ)) :
    0 < (discriminant n a:ℝ) ∧ move n a=z := by
  have p := radical_pos h e
  have k := radical_square h e
  have r := (pow_pos p 2).trans_eq k
  obtain ⟨l,t⟩ := root_spec (by decide : 0 < 2) r
  have f := (pow_left_inj₀ l.le p.le (by decide : 2 ≠ 0)).mp (t.trans k.symm)
  refine ⟨r,?_⟩
  rw [move,f,radical,sub_add_cancel]
  have hz := h.pos
  field_simp

theorem move_spec (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y)
    (k : a ∈ labels n x y) :
    move n a ∈ changes n x y ∧ cut n (move n a)=(a:ℝ) ∧ label n (move n a)=a := by
  obtain ⟨z,f,w⟩ := (label_bij p q g e).2.2 k
  have r := (label_exact p q g f).trans (congrArg Nat.cast w)
  rw [(formula (between p q f.1.le f.2.1.le) r).2]
  exact ⟨f,r,w⟩

theorem move_bij (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y) :
    Set.BijOn (move n) ↑(labels n x y) (changes n x y) := by
  refine ⟨fun _ k => (move_spec p q g e k).1,?_,?_⟩
  · intro a i b j k
    have u := (move_spec p q g e i).2.2
    have v := (move_spec p q g e j).2.2
    exact u.symm.trans ((congrArg (label n) k).trans v)
  intro z h
  exact ⟨label n z,(label_bij p q g e).1 h,
    (formula (between p q h.1.le h.2.1.le) (label_exact p q g h)).2⟩

theorem move_order (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y)
    (i : a ∈ labels n x y) (j : b ∈ labels n x y) :
    move n a < move n b ↔ a < b := by
  obtain ⟨u,_,l⟩ := move_spec p q g e i
  obtain ⟨v,_,r⟩ := move_spec p q g e j
  rw [ordered p q g u v,l,r]

theorem move_data (p : Zone n x) (q : Zone n y) (g : Wins n x 3) (e : x < y)
    (k : a ∈ labels n x y) :
    (∀ r : ℚ, move n a ≠ (r:ℝ)) ∧
    {ls | Best n (move n a) ls}.ncard=2 ∧
    ∀ ls, Best n (move n a) ls ↔ ls=option n a ∨ ls=option n (a+1) := by
  obtain ⟨u,r,_⟩ := move_spec p q g e k
  have t := between p q u.1.le u.2.1.le
  have w := after p t g u.1
  exact ⟨irrational t r,gap_count t w r,fun _ => two t w r⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
