module
public import WordBases.FoldOrbitSign

/-! All optimal four-site vectors are read from the closed unit interval starting at the cut. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def Pick (n : ℕ) (z : ℝ) (a : ℕ) : Prop :=
  cut n z ≤ (a:ℝ) ∧ (a:ℝ) ≤ cut n z+1

theorem pair_of_pick (h : Zone n z) (q : Pick n z a) : Pair n z a := by
  obtain ⟨u,v⟩ := axis_floor h
  obtain ⟨l,r⟩ := offset_bounds h
  unfold Pick cut at q
  have low : center n z ≤ a := by
    by_contra! g
    have e : (a:ℝ)+1 ≤ center n z := by exact_mod_cast g
    linarith only [e,q.1,u,r]
  have high : a ≤ center n z+1 := by
    by_contra! g
    have e : (center n z:ℝ)+1+1 ≤ a := by exact_mod_cast g
    linarith only [e,q.2,v,l]
  unfold Pair
  omega

theorem select (h : Zone n z) :
    Pair n z a ∧ value n z a=four n z ↔ Pick n z a := by
  obtain ⟨u,v⟩ := axis_floor h
  obtain ⟨l,r⟩ := offset_bounds h
  have p : (center n z:ℝ) ≤ cut n z+1 := by unfold cut;linarith only [r,u]
  have t : cut n z ≤ (center n z:ℝ)+1 := by unfold cut;linarith only [l,v]
  constructor
  · rintro ⟨g,w⟩
    rcases g with rfl|rfl
    · exact ⟨(compare h).mp ((left_gap h).mp w),p⟩
    have j := (compare_right h).mp ((right_gap h).mp w)
    unfold Pick
    rw [Nat.cast_add,Nat.cast_one]
    exact ⟨t,add_le_add_left j 1⟩
  intro q
  have g := pair_of_pick h q
  refine ⟨g,?_⟩
  rcases g with rfl|rfl
  · exact (left_gap h).mpr ((compare h).mpr q.1)
  apply (right_gap h).mpr
  apply (compare_right h).mpr
  have e := q.2
  rw [Nat.cast_add,Nat.cast_one] at e
  exact le_of_add_le_add_right e

theorem chosen (h : Zone n z) (g : Wins n z 3) (q : Pick n z a) :
    (option n a).length=n ∧ occupied (option n a)=4 ∧ mass z (option n a)=peak z n := by
  obtain ⟨p,e⟩ := (select h).mpr q
  obtain ⟨l,c,f,_⟩ := option_data h p
  refine ⟨l,c,?_⟩
  rw [f,e,← four_value h g,mul_div_cancel₀ _ (pow_pos h.pos 2).ne']

theorem winners (h : Zone n z) (g : Only n z 3) (e : ls.length=n) :
    mass z ls=peak z n ↔ ∃ a, Pick n z a ∧ ls=option n a := by
  constructor
  · intro w
    obtain ⟨a,p,q,t⟩ := four_exact h e (g ls e w) w
    exact ⟨a,(select h).mp ⟨p,t.symm.trans (four_value h (g.wins h.pos))⟩,q⟩
  rintro ⟨a,k,rfl⟩
  exact (chosen h (g.wins h.pos) k).2.2

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
