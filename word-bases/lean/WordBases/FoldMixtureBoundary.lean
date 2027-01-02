module
public import WordBases.FoldMixtureTally

/-! Invert the forecast exactly, including perfect squares. The real cutoff agrees with the integer cell endpoints. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

def boundary (y : ℝ) := ⌊4*y^2/27⌋₊+1

theorem floor_pair (y : ℝ) :
    4*y^2/27 < (boundary y:ℝ) ∧ (boundary y:ℝ) ≤ 4*y^2/27+1 := by
  rw [boundary,Nat.cast_add,Nat.cast_one]
  exact ⟨Nat.lt_floor_add_one _,add_le_add (Nat.floor_le (by positivity)) le_rfl⟩

theorem boundary_nat (m : ℕ) : boundary m = beginCell m := by
  have h : 27*(4*m^2/27) ≤ 4*m^2 := by omega
  have g : 4*m^2 < 27*(4*m^2/27+1) := by omega
  have p : 27*(↑(4*m^2/27:ℕ):ℝ) ≤ 4*(m:ℝ)^2 := by exact_mod_cast h
  have q : 4*(m:ℝ)^2 < 27*(↑(4*m^2/27:ℕ)+1:ℝ) := by exact_mod_cast g
  unfold boundary beginCell
  congr 1
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.floor_lt (by positivity),Nat.cast_succ]
    linarith only [q]
  exact Nat.le_floor (by linarith only [p])

theorem boundary_mono (l : 0 ≤ x) (h : x ≤ y) : boundary x ≤ boundary y := by
  apply Nat.add_le_add_right
  exact Nat.floor_mono (by linarith only [pow_le_pow_left₀ l h 2] : 4*x^2/27 ≤ 4*y^2/27)

theorem boundary_lt (l : 0 ≤ y) (h : 2 ≤ n) :
    boundary y < n ↔ y < forecast n 2 := by
  have b : boundary y < n ↔ ⌊4*y^2/27⌋₊ < n-1 := by unfold boundary;omega
  have v := prediction_level h
  rw [cast_level (by omega)] at v
  rw [b,Nat.floor_lt (by positivity),Nat.cast_sub (by omega),Nat.cast_one]
  constructor
  · intro a
    by_contra! bad
    have p := forecast_pos h (by decide : 0 < 2)
    linarith only [v,a,pow_le_pow_left₀ p.le bad 2]
  intro a
  linarith only [v,pow_lt_pow_left₀ a l (by decide : 2 ≠ 0)]

theorem begin_lt (h : 2 ≤ n) :
    beginCell m < n ↔ (m:ℝ) < forecast n 2 := by
  rw [← boundary_nat,boundary_lt (Nat.cast_nonneg _) h]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
