module
public import WordBases.FoldOrbitExplicit

/-! Even a rational squared weight precludes simultaneous distinct four-site winners, in particular at the nominal junction. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem length_bound (h : Zone n z) : 6*(1/z) < (n:ℝ)-1 := by
  have r := reciprocal h
  have t := mul_nonneg (sub_nonneg.mpr r) (by linarith only [r] : 0 ≤ 1/z)
  have b := coeff_lower h
  unfold coeff at b
  rw [show (4:ℝ)/z=4*(1/z) by ring] at b
  linarith only [r,t,b]

theorem inverse_square_irrational (h : Zone n z) (e : cut n z=(a:ℝ)) (q : ℚ) :
    (1/z)^2 ≠ (q:ℝ) := by
  intro k
  have p : cubic 0 1 0 (-q) (1/z)=0 := by rw [cubic,k];simp
  have r := conjugate_zero h e _ _ _ _ p
  simp only [cubic,Rat.cast_zero,Rat.cast_one,Rat.cast_neg,zero_mul,zero_add,one_mul,add_zero] at r
  have t : -(other n a z) > 1/z := by linarith only [length_bound h,other_bound h e]
  have f := pow_lt_pow_left₀ t (one_div_pos.mpr h.pos).le (by decide : 2 ≠ 0)
  linarith only [r,f,k]

theorem square_irrational (h : Zone n z) (e : cut n z=(a:ℝ)) (q : ℚ) :
    z^2 ≠ (q:ℝ) := by
  intro k
  apply inverse_square_irrational h e (1/q)
  rw [div_pow,one_pow,k,Rat.cast_div,Rat.cast_one]

theorem unique_square (h : Zone n z) (g : Only n z 3) {q : ℚ} (r : z^2=(q:ℝ)) :
    ∃! ls, Best n z ls := by
  obtain ⟨ls,l,f⟩ := (peak_spec h.pos n).2.2
  have a : Best n z ls := ⟨l,f⟩
  refine ⟨ls,a,?_⟩
  intro ys b
  by_contra d
  obtain ⟨i,e⟩ := (multiple h g).mp ⟨ys,ls,b,a,d⟩
  exact square_irrational h e q r

def nominal (n : ℕ) := sample (junction 2) n

theorem nominal_spec (g : startN ≤ n) :
    Zone n (nominal n) ∧ Only n (nominal n) 3 ∧
    scaled n (nominal n)=27/4 ∧ threshold n 2 < nominal n := by
  have k := (segment g).1
  obtain ⟨p,e⟩ := sample_spec (junction_pos (by decide : 0 < 2)) k
  have h := in_zone g p (by rw [e];norm_num [leftX,junction_two]) e.le
  have d := (second g).2.2.2
  exact ⟨h,h.upper_only e.ge,e.trans junction_two,scale_lt k p (d.trans_eq e.symm)⟩

theorem nominal_rational_square (g : startN ≤ n) :
    (nominal n)^2=(((27/4)/((n:ℚ)-1):ℚ):ℝ) := by
  have k := (nominal_spec g).2.2.1
  have t := length_pos (segment g).1
  push_cast
  rw [eq_div_iff t.ne',mul_comm]
  exact k

theorem nominal_unique (g : startN ≤ n) : ∃! ls, Best n (nominal n) ls :=
  unique_square (nominal_spec g).1 (nominal_spec g).2.1 (nominal_rational_square g)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
