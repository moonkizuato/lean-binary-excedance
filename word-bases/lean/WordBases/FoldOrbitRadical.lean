module
public import WordBases.FoldOrbitEquality
public import WordBases.FoldOrbitDescent

/-! An integral discriminant puts every tie strictly between consecutive squares and rules out rational weights. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def discriminant (n a : ℕ) : ℤ :=
  4*((n:ℤ)-1-4*a)^2+6*((2*(a:ℤ)-1)*((n:ℤ)-1-2*a)-2*(a:ℤ)^2)

def radical (n a : ℕ) (z : ℝ) := 6/z-2*((n:ℝ)-1-4*a)

theorem tie_center (h : Zone n z) (e : cut n z=(a:ℝ)) : a=center n z := by
  obtain ⟨i,j⟩ := pick_adjacent.mpr e
  have l := pair_of_pick h i
  have r := pair_of_pick h j
  unfold Pair at *
  omega

theorem zero_test (h : Zone n z) (e : cut n z=(a:ℝ)) :
    jumpTest z a (gapSize n a)=0 := by
  have l := ((slots h).2.2 a (Or.inl (tie_center h e))).2.2
  rw [factor h l,e,sub_self,zero_mul,mul_zero]

theorem radical_square (h : Zone n z) (e : cut n z=(a:ℝ)) :
    radical n a z^2=(discriminant n a:ℝ) := by
  have k := zero_test h e
  have r := ((slots h).2.2 a (Or.inl (tie_center h e))).2.2
  have g : (gapSize n a:ℝ)=(n:ℝ)-1-2*a := by
    have u : (n:ℝ)=(a:ℝ)+(gapSize n a:ℝ)+a+1 := by exact_mod_cast r
    linarith only [u]
  rw [jumpTest,g] at k
  unfold radical discriminant
  push_cast
  have p := h.pos
  field_simp
  linarith only [k]

theorem radical_between (h : Zone n z) (e : cut n z=(a:ℝ)) :
    (n:ℝ)-a-2 < radical n a z ∧ radical n a z < (n:ℝ)-a-1 := by
  have r : radical n a z=(n:ℝ)+2-a-9*offset n z := by
    unfold cut axis at e
    unfold radical
    rw [show (6:ℝ)/z=3*(2/z) by ring]
    linarith only [e]
  rw [r]
  constructor <;> linarith only [(offset_bounds h).1,(offset_bounds h).2]

theorem radical_irrational (h : Zone n z) (e : cut n z=(a:ℝ)) (q : ℚ) :
    radical n a z ≠ (q:ℝ) := by
  obtain ⟨l,r⟩ := radical_between h e
  apply square_gap (m := (n:ℤ)-a-2) (radical_square h e) _ _ q
  · push_cast;exact l
  push_cast
  linarith only [r]

theorem irrational (h : Zone n z) (e : cut n z=(a:ℝ)) (q : ℚ) : z ≠ (q:ℝ) := by
  intro k
  apply radical_irrational h e (6/q-2*((n:ℚ)-1-4*a))
  unfold radical
  rw [k]
  push_cast
  rfl

theorem unique_rational (h : Zone n z) (g : Only n z 3) {q : ℚ} (r : z=(q:ℝ)) :
    ∃! ls, Best n z ls := by
  obtain ⟨ls,l,f⟩ := (peak_spec h.pos n).2.2
  have a : Best n z ls := ⟨l,f⟩
  refine ⟨ls,a,?_⟩
  intro ys b
  by_contra d
  obtain ⟨i,e⟩ := (multiple h g).mp ⟨ys,ls,b,a,d⟩
  exact irrational h e q r

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
