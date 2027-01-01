module
public import WordBases.FoldAdvanceInteger

/-! The floor of the second forecast identifies a unique cell of lengths that begins with a short exceptional block. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem tick_second (n m : ℕ) : m ≤ tick n 2 ↔ 4*m^2 ≤ level n := by
  rw [tick,Nat.le_sqrt,Nat.le_div_iff_mul_le (by decide),level]
  norm_num [sq,mul_comm,mul_assoc,mul_left_comm]

theorem second_cell (n m : ℕ) :
    tick n 2=m ↔ 4*m^2 ≤ level n ∧ level n < 4*(m+1)^2 := by
  have := tick_second n m
  have := tick_second n (m+1)
  omega

theorem tick_min (e : 675000001 ≤ n) : 67500 ≤ tick n 2 := by
  rw [tick_second,level]
  omega

theorem far_apart (h : 67500 ≤ m) :
    4*m^2+65 < 4*(m+1)^2 := by linarith only [h]

theorem above_cut (e : 675000001 ≤ n) (g : tick n 2=m) :
    level n ≤ 4*(j+2)^2+65 ↔ m < j+2 ∨ (m=j+2 ∧ level n ≤ 4*m^2+65) := by
  obtain ⟨a,b⟩ := (second_cell n m).mp g
  have t := tick_min e
  rcases lt_trichotomy (j+2) m with h|h|h
  · have f : 4*(j+2)^2+65 < 4*m^2 := by
      have p := Nat.pow_le_pow_left (by omega : j+2 ≤ m-1) 2
      have u : 4*(m-1)^2+65 < 4*m^2 := by
        have w : 4*((m-1)+1)^2 = 4*m^2 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
        rw [← w]
        linarith only [show 10 ≤ m-1 by omega]
      omega
    omega
  · rw [h];omega
  have u := Nat.pow_le_pow_left (show m+1 ≤ j+2 from h) 2
  omega

theorem below_forecast (g : tick n 2=m) :
    4*j^2 < level n ↔ j < m ∨ (j=m ∧ 4*m^2 < level n) := by
  obtain ⟨a,b⟩ := (second_cell n m).mp g
  rcases lt_trichotomy j m with h|h|h
  · have u := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    omega
  · rw [h];omega
  have u := Nat.pow_le_pow_left (show m+1 ≤ j from h) 2
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
