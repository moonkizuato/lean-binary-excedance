module
public import WordBases.FoldAdvanceUpper
public import WordBases.FoldAdvanceJunction

/-! A winning support at scaled length at least six is in the power phase. The half-envelope truncation can then be removed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem three (p : Light n z) (h : 6 ≤ scaled n z) : 3 ≤ n := by
  have a := p.room_for_gaps (r:=2) (by norm_num;linarith only [h])
  omega

theorem power_phase (p : Light n z) (h : 6 ≤ scaled n z) (win : Wins n z r) :
    2 ≤ r ∧ (r:ℝ) < scaled n z := by
  have hn : 2 ≤ n := by have := three p h; omega
  have hx : 0 ≤ scaled n z := by linarith only [h]
  have i : 2 ≤ r := by
    by_contra! bad
    obtain ⟨ls,f,g,c₀⟩ := win
    have d := (sparse p.pos hn f (by omega : occupied ls ≤ 2)).1
    rw [g,ends_mass z hn,← div_le_iff₀' (pow_pos p.pos 2)] at d
    change peak z n/z^2 ≤ 2+scaled n z at d
    have b := p.peak_above (r:=2) (by norm_num;linarith only [h]) le_rfl
    rw [term] at b
    push_cast at b
    linarith only [h,p.pos,b,d,sq_nonneg (scaled n z-6)]
  refine ⟨i,?_⟩
  by_contra! bad
  have q := p.near hn win
  rw [later _ i] at q
  have a := mul_le_mul_of_nonneg_left (envelope_two hx)
    (show 0 ≤ 1-17*z by linarith only [p.low])
  linarith only [a,q,p.low,tail_le hx bad]

theorem fee_small (p : Light n z) (e : (r:ℝ) ≤ scaled n z) :
    1/2 < 1-(5*(r:ℝ)+8)*z^2 := by
  have t := mul_le_mul_of_nonneg_right (p.index e) p.pos.le
  have g := mul_le_mul_of_nonneg_right p.low p.pos.le
  linarith only [t,g,p.low]

theorem near_power (p : Light n z) (h : 6 ≤ scaled n z) (win : Wins n z r) :
    (1-(5*(r:ℝ)+8)*z^2)*roof (shifted n z) ≤ term (shifted n z) r := by
  obtain ⟨hr,e⟩ := power_phase p h win
  have a := (floor_shift p h).trans (cap_winner p h (three p h) win hr)
  unfold cap at a
  have d : (1-(5*(r:ℝ)+8)*z^2)*roof (shifted n z) ≤
      max (term (shifted n z) r) (roof (shifted n z)/2) := by linarith only [a]
  have b := roof_pos (show 0 ≤ shifted n z by linarith only [h,scaled_le_shifted n p.pos])
  exact (le_max_iff.mp d).resolve_right (by
    linarith only [mul_lt_mul_of_pos_right (fee_small p e.le) b])

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
