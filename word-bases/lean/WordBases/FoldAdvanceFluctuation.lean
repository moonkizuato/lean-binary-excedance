module
public import WordBases.FoldAdvanceInverse

/-! The periodic count error at the cell boundaries and the normalized error at an arbitrary positive length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def residual3 (m : ℕ) := 27*((fullCount m:ℝ)+155000)-62*(m:ℝ)

def discrepancy (n : ℕ) := 27*((count3 n:ℝ)+155000)-62*forecast n 2

theorem residue3 (e : 67500 ≤ m) :
    residual3 m=27*(subtotal m:ℝ)-62*(↑(m%27:ℕ):ℝ) := by
  have g : (fullCount m:ℝ)+155000=62*(↑(m/27:ℕ):ℝ)+subtotal m := by
    exact_mod_cast full_formula e
  have h : (↑(m%27:ℕ):ℝ)+27*(↑(m/27:ℕ):ℝ)=m := by
    exact_mod_cast Nat.mod_add_div m 27
  unfold residual3
  linarith only [g,h]

theorem residual_bounds (e : 67500 ≤ m) : -26 ≤ residual3 m ∧ residual3 m ≤ 18 := by
  have a : 62*(↑(m%27:ℕ):ℝ) ≤ 27*(subtotal m:ℝ)+26 := by exact_mod_cast (residue_bounds m).1
  have b : 27*(subtotal m:ℝ) ≤ 62*(↑(m%27:ℕ):ℝ)+18 := by exact_mod_cast (residue_bounds m).2
  rw [residue3 e]
  constructor <;> linarith only [a,b]

theorem prediction_level (hn : 2 ≤ n) : (level n:ℝ)=4*(forecast n 2)^2 := by
  have h := forecast_sq hn (by decide : 0 < 2)
  rw [junction_two] at h
  rw [cast_level (by omega)]
  linarith only [h]

theorem prediction_cell (e : 675000001 ≤ n) (g : tick n 2=m) :
    (m:ℝ) ≤ forecast n 2 ∧ forecast n 2 < (m:ℝ)+1 := by
  have h : 2 ≤ n := by omega
  have d := forecast_pos h (by decide : 0 < 2)
  obtain ⟨a,b⟩ := tick_band (by decide : 2 ≤ 2) h
  rw [g,← forecast_sq h (by decide : 0 < 2)] at a b
  constructor
  · by_contra! bad
    exact a.not_gt (pow_lt_pow_left₀ bad d.le (by decide))
  by_contra! bad
  exact b.not_ge (pow_le_pow_left₀ (by positivity) bad 2)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
