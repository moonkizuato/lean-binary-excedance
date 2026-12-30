module
public import WordBases.FoldQuartetSecond

/-! At a second switch the two sharp mass bounds give a cubic expansion in the weight with a quartic remainder. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

abbrev lag (n : ℕ) (z : ℝ) := 9/4-mid n z

theorem residual (h : Zone n z) (s : Switch n 2 z) :
    -(11*z^4) ≤ lag n z*mid n z^2-z^2*(4+2*mid n z-4*z) ∧
      lag n z*mid n z^2-z^2*(4+2*mid n z-4*z) ≤ 3/4*z^4 := by
  obtain ⟨l,u⟩ := sharp_peak h s.right
  have p := triple_ceiling h s.left
  obtain ⟨ls,g,w,k⟩ := s.left
  have hn : 3 ≤ n := by have := h.len;omega
  have d := (triple_exact h.pos (by linarith only [h.low]) hn g k w).2
  have v : 9/4*mid n z^2-z^4/4 ≤ peak z n/z^2 := by
    rw [d,mid]
    linarith only [(centered z hn).1]
  unfold target at l u
  unfold lag
  constructor <;> linarith only [p,l,u,v]

theorem lag_bounds (h : Zone n z) (s : Switch n 2 z) :
    0 ≤ lag n z ∧ lag n z ≤ 2*z^2 := by
  have e := earlier h s.left
  rw [junction_two] at e
  have p : 0 ≤ lag n z := by unfold lag mid; linarith only [e,sq_nonneg z]
  have t : 5 ≤ mid n z^2 := by
    have d := h.middle.1
    linarith only [pow_le_pow_left₀ (by norm_num) d 2]
  refine ⟨p,?_⟩
  linarith only [mul_le_mul_of_nonneg_left t p,(residual h s).2,
    mul_le_mul_of_nonneg_right h.middle.2 (sq_nonneg z),
    mul_le_mul_of_nonneg_right h.square (sq_nonneg z),pow_pos h.pos 3,sq_nonneg z]

theorem lag_error (h : Zone n z) (s : Switch n 2 z) :
    |(81/16)*lag n z - (17/2-4*z)*z^2| ≤ 21*z^4 := by
  obtain ⟨p,q⟩ := lag_bounds h s
  obtain ⟨l,u⟩ := residual h s
  have t : 0 ≤ lag n z^2*(9/4+mid n z) :=
    mul_nonneg (sq_nonneg _) (by linarith only [h.high])
  have v := mul_le_mul (pow_le_pow_left₀ p q 2)
    (show 9/4+mid n z ≤ 5 by linarith only [h.middle.2])
    (by linarith only [h.high]) (sq_nonneg _)
  have r := mul_le_mul_of_nonneg_left q (sq_nonneg z)
  have d := mul_nonneg (sq_nonneg z) p
  unfold lag at *
  exact abs_le.mpr ⟨by linarith only [t,l,r,pow_nonneg h.pos.le 4],
    by linarith only [u,v,d,pow_nonneg h.pos.le 4]⟩

theorem second_residual (h : Zone n z) (s : Switch n 2 z) :
    |scaled n z+4*z-junction 2-(-(82/27)*z^2+64/27*z^3)| ≤ 13*z^4 ∧
    |scaled n z+4*z-junction 2| ≤ 4*z^2 := by
  obtain ⟨p,q⟩ := lag_bounds h s
  obtain ⟨l,u⟩ := abs_le.mp (lag_error h s)
  rw [junction_two]
  unfold lag mid at p q l u
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [p,q,l,u,pow_nonneg h.pos.le 4,sq_nonneg z]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
