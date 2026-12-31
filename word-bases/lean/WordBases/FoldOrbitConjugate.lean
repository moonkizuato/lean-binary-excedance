module
public import WordBases.FoldOrbitRadical
public import WordBases.FoldOrbitMonotone

/-! Evaluating a cubic at either of two conjugate roots. Only the rationality of their sum and product is used. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def cubic (a b c d : ℚ) (x : ℝ) :=
  (a:ℝ)*x^3+(b:ℝ)*x^2+(c:ℝ)*x+(d:ℝ)

theorem remainder (a b c d s t : ℚ) (e : x+y=(s:ℝ)) (f : x*y=(t:ℝ)) :
    cubic a b c d x =
      ((↑(a*(s^2-t)+b*s+c)):ℝ)*x+((↑(d-(a*s+b)*t)):ℝ) := by
  unfold cubic
  push_cast
  rw [← e,← f]
  ring

theorem conjugate (a b c d : ℚ) {s t : ℚ} (e : x+y=(s:ℝ)) (f : x*y=(t:ℝ))
    (g : ∀ q : ℚ, x ≠ (q:ℝ)) (p : cubic a b c d x=0) : cubic a b c d y=0 := by
  rw [remainder a b c d s t e f] at p
  rw [remainder a b c d s t ((add_comm y x).trans e) ((mul_comm y x).trans f)]
  let l := a*(s^2-t)+b*s+c
  let r := d-(a*s+b)*t
  change (l:ℝ)*x+(r:ℝ)=0 at p
  change (l:ℝ)*y+(r:ℝ)=0
  by_cases h : (l:ℝ)=0
  · rw [h,zero_mul] at p ⊢
    exact p
  apply (g (-r/l) ?_).elim
  rw [Rat.cast_div,Rat.cast_neg,eq_div_iff h]
  linarith only [p]

def other (n a : ℕ) (z : ℝ) := 2/3*((n:ℝ)-1-4*a)-1/z

theorem conjugate_zero (h : Zone n z) (e : cut n z=(a:ℝ)) (A B C D : ℚ)
    (f : cubic A B C D (1/z)=0) : cubic A B C D (other n a z)=0 := by
  apply conjugate A B C D (x := 1/z)
    (s := 2/3*((n:ℚ)-1-4*a))
    (t := ((2*(a:ℚ)-1)*((n:ℚ)-1-2*a)-2*(a:ℚ)^2)/(-6)) _ _ _ f
  · unfold other
    push_cast
    ring
  · have k := radical_square h e
    unfold radical discriminant at k
    push_cast at k
    rw [show (6:ℝ)/z=6*(1/z) by ring] at k
    unfold other
    push_cast
    linarith only [k]
  intro q w
  apply irrational h e (1/q)
  rw [Rat.cast_div,Rat.cast_one,← w,one_div_div,div_one]

theorem other_bound (h : Zone n z) (e : cut n z=(a:ℝ)) :
    other n a z < -((n:ℝ)-1)/6 := by
  have r := reciprocal h
  have t := mul_nonneg (sub_nonneg.mpr r) (by linarith only [r] : 0 ≤ 1/z)
  have b := coeff_lower h
  unfold coeff at b
  unfold cut axis at e
  rw [show (4:ℝ)/z=4*(1/z) by ring] at b
  rw [show (2:ℝ)/z=2*(1/z) by ring] at e
  unfold other
  linarith only [r,t,b,e,(offset_bounds h).2]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
