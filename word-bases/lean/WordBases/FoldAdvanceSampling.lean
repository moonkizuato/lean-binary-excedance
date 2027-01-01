module
public import WordBases.FoldAdvanceFlat

/-! A rounded square gives a prescribed position in a nominal cell. Clamping at the end of the short run keeps the count fixed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def place (m : ℕ) (y : ℝ) := max (endBlock m) (⌊4*y^2/27⌋₊+1)

theorem place_floor (h : 67500 ≤ m) (y : ℝ) :
    m ≤ place m y ∧ 675000001 ≤ place m y := by
  have a : m ≤ beginCell m := by
    have t := Nat.mul_le_mul_right m (show 27 ≤ m by omega)
    unfold beginCell
    rw [sq]
    omega
  have b := begin_bound h
  have d := (lengths_23 m).1
  unfold runLength at d
  unfold place
  omega

theorem place_upper (h : 67500 ≤ m) (l : (m:ℝ) ≤ y) (u : y ≤ (m:ℝ)+1) :
    place m y ≤ beginCell (m+1) := by
  refine max_le (block_end h).le ?_
  unfold beginCell
  apply Nat.add_le_add_right
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 27)]
  have a := Nat.floor_le (by positivity : 0 ≤ 4*y^2/27)
  have b := pow_le_pow_left₀ ((Nat.cast_nonneg _).trans l) u 2
  have d : (↑⌊4*y^2/27⌋₊:ℝ)*27 ≤ 4*((m:ℝ)+1)^2 := by linarith only [a,b]
  exact_mod_cast d

theorem place_count (h : 67500 ≤ m) (l : (m:ℝ) ≤ y) (u : y ≤ (m:ℝ)+1) :
    count3 (place m y)=fullCount (m+1) :=
  flat h (le_max_left ..) (place_upper h l u)

theorem place_level (l : (m:ℝ) ≤ y) :
    |(level (place m y):ℝ)-4*y^2| ≤ 65 := by
  have a := Nat.floor_le (by positivity : 0 ≤ 4*y^2/27)
  have b := Nat.lt_floor_add_one (4*y^2/27)
  have q : 27*⌊4*y^2/27⌋₊ ≤ level (place m y) := by unfold place level;omega
  have d : 27*(↑⌊4*y^2/27⌋₊:ℝ) ≤ level (place m y) := by exact_mod_cast q
  refine abs_le.mpr ⟨by linarith only [d,b],?_⟩
  rcases le_total (endBlock m) (⌊4*y^2/27⌋₊+1) with t|t
  · rw [place,max_eq_right t,level,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [a]
  have f : level (endBlock m) ≤ 4*m^2+65 := by unfold level endBlock;omega
  have g : (level (endBlock m):ℝ) ≤ 4*(m:ℝ)^2+65 := by exact_mod_cast f
  rw [place,max_eq_left t]
  linarith only [g,pow_le_pow_left₀ (Nat.cast_nonneg _) l 2]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
