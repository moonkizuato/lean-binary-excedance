module
public import WordBases.FoldAdvanceWinner

/-! The peak and every winning rank satisfy relative estimates against the shifted power envelope. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem winner_upper (p : Light n z) (h : 6 ≤ scaled n z) (win : Wins n z r) :
    peak z n/z^2 ≤ term (shifted n z) r+(5*(r:ℝ)+3)*z^2*roof (shifted n z) := by
  obtain ⟨hr,e⟩ := power_phase p h win
  have a := cap_winner p h (three p h) win hr
  have b := roof_pos (show 0 ≤ shifted n z by linarith only [h,scaled_le_shifted n p.pos])
  have d : roof (shifted n z)/2 ≤ term (shifted n z) r := by
    linarith only [near_power p h win,mul_lt_mul_of_pos_right (fee_small p e.le) b]
  rwa [cap,max_eq_left d] at a

theorem relative (p : Light n z) (h : 6 ≤ scaled n z) :
    1-5*z^2 ≤ peak z n/z^2/roof (shifted n z) ∧
    peak z n/z^2/roof (shifted n z) ≤ 1+(5*scaled n z+3)*z^2 := by
  have g : 0 ≤ shifted n z := by linarith only [h,scaled_le_shifted n p.pos]
  have v := roof_pos g
  refine ⟨(le_div_iff₀ v).mpr (floor_shift p h),(div_le_iff₀ v).mpr ?_⟩
  obtain ⟨ls,f,w⟩ := (peak_spec p.pos n).2.2
  have hn : 2 ≤ n := by have := three p h; omega
  have c := winner_min p.pos hn f w
  let r := occupied ls-1
  have win : Wins n z r := ⟨ls,f,w,by unfold r;omega⟩
  have e := (power_phase p h win).2
  linarith only [winner_upper p h win,(roof_spec g).1 r,
    mul_le_mul_of_nonneg_right e.le (mul_nonneg (sq_nonneg z) v.le)]

theorem compare_power (p : Light n z) (h : 6 ≤ scaled n z) (win : Wins n z r)
    (hk : 2 ≤ k) :
    (1-(5*(r:ℝ)+8)*z^2)*branch (shifted n z) k ≤ branch (shifted n z) r := by
  obtain ⟨hr,e⟩ := power_phase p h win
  rw [later _ hr,later _ hk]
  have g : 0 ≤ shifted n z := by linarith only [h,scaled_le_shifted n p.pos]
  exact (mul_le_mul_of_nonneg_left ((roof_spec g).1 k)
    (by linarith only [fee_small p e.le])).trans (near_power p h win)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
