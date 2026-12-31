module
public import WordBases.FoldOrbitConjugate

/-! The centered three-site comparison is a cubic in reciprocal weight. Its value at the conjugate of any gap tie is strictly positive. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def contest (a b i j : ℕ) (v : ℝ) :=
  (b:ℝ)*(2*v+a-1)^2+v^2*(2*((a:ℝ)-1)-2*((i:ℝ)+j-2)*v-((i:ℝ)-1)*(j-1))

theorem contest_form (a b i j : ℕ) (v : ℝ) :
    contest a b i j v =
      cubic (-2*((i:ℚ)+j-2)) (4*b+2*((a:ℚ)-1)-((i:ℚ)-1)*(j-1))
        (4*b*((a:ℚ)-1)) (b*((a:ℚ)-1)^2) v := by
  unfold contest cubic
  push_cast
  ring

theorem contest_value (p : 0 < z) (n a : ℕ) :
    value n z a - splitValue z n =
      z^6 * contest a (gapSize n a) (SparseEnds.lower n) (higher n) (1/z) := by
  rw [value,balanced_score,splitValue]
  unfold contest rate
  field_simp
  ring

theorem contest_pos (g : 4 ≤ n) (e : i+1+j=n) (p : 0 < a)
    (r : v < -((n:ℝ)-1)/6) (b : ℕ) : 0 < contest a b i j v := by
  have d : (4:ℝ) ≤ n := by exact_mod_cast g
  have t : (i:ℝ)+1+j=n := by exact_mod_cast e
  have k : (1:ℝ) ≤ a := by exact_mod_cast p
  have u : 0 < (i:ℝ)+j-2 := by linarith only [d,t]
  have l : v < -((i:ℝ)+j-2)/6 := by linarith only [t,r]
  have h : 0 < 2*((a:ℝ)-1)-2*((i:ℝ)+j-2)*v-((i:ℝ)-1)*(j-1) := by
    linarith only [mul_lt_mul_of_pos_left l u,sq_nonneg ((i:ℝ)-j),k,
      sq_nonneg ((i:ℝ)+j-2)]
  unfold contest
  exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (mul_pos (sq_pos_of_ne_zero (by linarith only [d,r] : v ≠ 0)) h)

theorem no_collision (h : Zone n z) (e : cut n z=(a:ℝ)) :
    value n z a ≠ splitValue z n := by
  intro w
  have t := contest_value h.pos n a
  rw [w,sub_self,eq_comm] at t
  have f := (mul_eq_zero.mp t).resolve_left (pow_pos h.pos 6).ne'
  rw [contest_form] at f
  have c := conjugate_zero h e _ _ _ _ f
  rw [← contest_form] at c
  have l := (halves (show 3 ≤ n by have := h.len;omega)).2.2.1
  have u := ((slots h).2.2 a (Or.inl (tie_center h e))).1
  exact (contest_pos h.len l u (other_bound h e) (gapSize n a)).ne' c

theorem separate (h : Zone n z) (t : four n z=splitValue z n) (a : ℕ) :
    cut n z ≠ (a:ℝ) := by
  intro e
  have p := (pick_adjacent.mpr e).1
  exact no_collision h e (((select h).mpr p).2.trans t)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
