module
public import WordBases.FoldOrbitSquare

/-! Sharp offset control at the true switch and at its nominal approximation. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem offset_identity (h : Zone n z) :
    27*(offset n z-19/54)=
      2*(scaled n z+4*z-27/4)*skew n z+z^2*(1-4*skew n z+3*skew n z^2) := by
  have e := skew_scaled h
  rw [coeff_scale h] at e
  unfold offset
  linarith only [e]

theorem bounded_tail (h : Zone n z) :
    0 < z^2*(1-4*skew n z+3*skew n z^2) ∧
    z^2*(1-4*skew n z+3*skew n z^2) < z^2 := by
  obtain ⟨a,b⟩ := skew_bounds h
  have p : 0 < 1-4*skew n z+3*skew n z^2 := by
    nlinarith only [a,b]
  have q : 1-4*skew n z+3*skew n z^2 < 1 := by
    nlinarith only [a,b]
  exact ⟨mul_pos (pow_pos h.pos 2) p,
    (mul_lt_mul_of_pos_left q (pow_pos h.pos 2)).trans_eq (mul_one _)⟩

theorem nominal_offset (h : startN ≤ n) :
    0 < offset n (nominal n)-19/54 ∧
    offset n (nominal n)-19/54 < 9/100*nominal n := by
  obtain ⟨p,_,d,_⟩ := nominal_spec h
  obtain ⟨a,b⟩ := bounded_tail p
  have k := offset_identity p
  rw [d] at k
  have r := (skew_bounds p).2
  constructor
  · linarith only [k,a,mul_pos p.pos (skew_spec p).1]
  linarith only [k,b,mul_lt_mul_of_pos_left r p.pos,mul_le_mul_of_nonneg_left p.low p.pos.le,p.pos]

theorem actual_offset (h : startN ≤ n) :
    |offset n (threshold n 2)-19/54| < threshold n 2^2 := by
  obtain ⟨s,p,_⟩ := second h
  have k := offset_identity p
  obtain ⟨a,b⟩ := bounded_tail p
  have t := (second_residual p s).2
  rw [junction_two,abs_le] at t
  have u := (skew_spec p).1
  have v := mul_lt_mul_of_pos_left (skew_bounds p).2 (pow_pos p.pos 2)
  apply abs_lt.mpr
  constructor
  · linarith only [k,a,v,mul_le_mul_of_nonneg_right t.1 u.le,pow_pos p.pos 2]
  linarith only [k,b,v,mul_le_mul_of_nonneg_right t.2 u.le,pow_pos p.pos 2]

theorem travel_bounds (h : startN ≤ n) :
    2+nominal n < travel n 2 ∧ travel n 2 ≤ 2+4*nominal n := by
  have e := (abs_le.mp (second_expansion h).short).1
  rw [Correction.offset,show advance 2=2 by norm_num [advance,Correction.slope]] at e
  refine ⟨(critical h).2,?_⟩
  unfold nominal travel
  unfold refWt at e
  linarith only [e]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
