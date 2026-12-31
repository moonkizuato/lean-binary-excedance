module
public import WordBases.FoldOrbitFamilies

/-! The first corrections in reciprocal weight and in the nominal rounding offset, with errors uniform from the initial length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem nominal_small (h : startN ≤ n) :
    0 < nominal n ∧ nominal n ≤ 1/10000 :=
  ⟨(nominal_spec h).1.pos,by linarith only [(nominal_spec h).1.low]⟩

theorem nominal_fine (h : startN ≤ n) :
    |3*(offset n (nominal n)-19/54)-64/243*nominal n| < nominal n^2 := by
  obtain ⟨p,_,t,_⟩ := nominal_spec h
  have k := offset_identity p
  rw [t] at k
  obtain ⟨a,b⟩ := bounded_tail p
  obtain ⟨l,r⟩ := nominal_offset h
  have e : skew n (nominal n)=1-2*offset n (nominal n) := by unfold offset;ring
  have f := congrArg (fun w : ℝ => nominal n*w) e
  apply abs_lt.mpr
  constructor <;> linarith only [k,a,b,f,mul_pos p.pos l,mul_lt_mul_of_pos_left r p.pos,
    pow_pos p.pos 2]

theorem travel_fine (h : startN ≤ n) :
    |travel n 2-(2+11/9*nominal n)| ≤ 3*nominal n^2 := by
  obtain ⟨a,b⟩ := abs_le.mp (second_series h)
  change -(20*nominal n^3) ≤ travel n 2-(2+11/9*nominal n-1520/729*nominal n^2) at a
  change travel n 2-(2+11/9*nominal n-1520/729*nominal n^2) ≤ 20*nominal n^3 at b
  have t := mul_le_mul_of_nonneg_right (nominal_small h).2 (sq_nonneg (nominal n))
  apply abs_le.mpr
  constructor <;> linarith only [a,b,t,sq_nonneg (nominal n)]

theorem lag_product (h : startN ≤ n) :
    0 < travel n 2*lag n-16/27 ∧ travel n 2*lag n-16/27 < 6*nominal n := by
  obtain ⟨p,q⟩ := nominal_small h
  obtain ⟨l,r⟩ := lag_bounds h
  obtain ⟨a,b⟩ := travel_bounds h
  have v : 0 < lag n := by linarith only [l,p]
  have w : lag n < 1 := by linarith only [r,q]
  exact ⟨by linarith only [mul_lt_mul_of_pos_right a v,l,mul_pos p v,p],
    by linarith only [mul_le_mul_of_nonneg_right b v.le,r,mul_lt_mul_of_pos_left w p]⟩

theorem lag_fine (h : startN ≤ n) :
    |lag n-8/27-196/729*nominal n| < 2*nominal n^2 := by
  obtain ⟨a,b⟩ := abs_le.mp (travel_fine h)
  obtain ⟨l,r⟩ := lag_product h
  have p := (nominal_small h).1
  apply abs_lt.mpr
  constructor <;> linarith only [lag_id h,a,b,mul_pos p l,mul_lt_mul_of_pos_left r p,pow_pos p 2]

theorem actual_fine (h : startN ≤ n) :
    |2*lag n+3*offset n (threshold n 2)-89/54-392/729*nominal n| <
      7*nominal n^2 := by
  obtain ⟨a,b⟩ := abs_lt.mp (lag_fine h)
  obtain ⟨l,r⟩ := abs_lt.mp (actual_offset h)
  have t := pow_lt_pow_left₀ (nominal_spec h).2.2.2 (second h).1.pos.le (by decide : 2 ≠ 0)
  apply abs_lt.mpr
  constructor <;> linarith only [a,b,l,r,t]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
