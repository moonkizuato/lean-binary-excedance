module
public import WordBases.FoldOrbitBias
public import WordBases.FoldOrbitSpacing

/-! In reciprocal weight the true second switch and its leading estimate are about eight twenty-sevenths apart. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def lag (n : ℕ) := 1/threshold n 2-1/nominal n

theorem lag_id (h : startN ≤ n) : (27/4-nominal n*travel n 2)*lag n=travel n 2 := by
  obtain ⟨p,_,t,_⟩ := nominal_spec h
  have r := (second h).1.pos
  have q := p.pos
  have e : 27/4-nominal n*travel n 2=((n:ℝ)-1)*nominal n*threshold n 2 := by
    unfold scaled at t
    change 27/4-nominal n*(((n:ℝ)-1)*(nominal n-threshold n 2))=_
    linarith only [t]
  rw [e,lag]
  change _=((n:ℝ)-1)*(nominal n-threshold n 2)
  field_simp

theorem lag_bounds (h : startN ≤ n) :
    8/27+4/27*nominal n < lag n ∧ lag n < 8/27+nominal n := by
  obtain ⟨p,_,_,f⟩ := nominal_spec h
  obtain ⟨l,r⟩ := travel_bounds h
  have a : 0 < nominal n := p.pos
  have b : nominal n ≤ 1/10000 := by linarith only [p.low]
  have c : 0 < travel n 2 := by linarith only [l,a]
  have d : travel n 2 ≤ 21/10 := by linarith only [r,b]
  have i : 0 < lag n := sub_pos.mpr (one_div_lt_one_div_of_lt (second h).1.pos f)
  have j : 0 < nominal n*travel n 2 := mul_pos a c
  have k : nominal n*travel n 2 ≤ 21/10*nominal n := by
    linarith only [mul_le_mul_of_nonneg_left d a.le]
  have v : 6 < 27/4-nominal n*travel n 2 := by linarith only [b,k]
  have m : lag n < 1 := by linarith only [lag_id h,d,mul_lt_mul_of_pos_right v i]
  constructor
  · linarith only [l,lag_id h,mul_pos j i]
  linarith only [k,r,lag_id h,mul_lt_mul_of_pos_left m j,a]

theorem delay_bounds (h : startN ≤ n) :
    16/81 < cut n (nominal n)-cut n (threshold n 2) ∧
    cut n (nominal n)-cut n (threshold n 2) < 16/81+2/3*nominal n := by
  obtain ⟨p,_,_,f⟩ := nominal_spec h
  have t := (second h).2.1
  obtain ⟨a,b⟩ := lag_bounds h
  obtain ⟨l,r⟩ := nominal_offset h
  have v := (abs_lt.mp (actual_offset h)).1
  have k : threshold n 2^2 < 1/10000*nominal n := by
    have u : threshold n 2 ≤ 1/10000 := by linarith only [t.low]
    rw [sq]
    exact (mul_le_mul_of_nonneg_right u t.pos.le).trans_lt
      (mul_lt_mul_of_pos_left f (by norm_num))
  constructor
  · unfold cut axis
    unfold lag at a
    rw [show (2:ℝ)/nominal n=2*(1/nominal n) by ring,
      show (2:ℝ)/threshold n 2=2*(1/threshold n 2) by ring]
    linarith only [v,r,k,a,p.pos]
  have i := (drift t p f).1
  unfold span at i
  unfold lag at b
  linarith only [i,b]

def early (n : ℕ) := changes n (threshold n 2) (nominal n)

theorem at_most_one (h : startN ≤ n) : (early n).ncard ≤ 1 := by
  obtain ⟨p,_,_,f⟩ := nominal_spec h
  obtain ⟨s,t,_⟩ := second h
  have b := (count_error t p s.right f).2
  have d := (lag_bounds h).2
  unfold span at b
  unfold lag at d
  have k : ((early n).ncard:ℝ) < 2 := by unfold early;linarith only [b,d,p.low]
  have q : (early n).ncard < 2 := by exact_mod_cast k
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
