module
public import WordBases.FoldAdvanceSecond

/-! An integer cutoff at rank two. Equality at a grid point is impossible for the true transition. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def level (n : ℕ) := 27*(n-1)

theorem cast_level (e : 1 ≤ n) : (level n:ℝ)=27*((n:ℝ)-1) := by
  rw [level,Nat.cast_mul,Nat.cast_sub e]
  norm_num

theorem cut_left (e : 675000001 ≤ n) (a : 4*(j+2)^2+65 < level n) :
    mesh n j < threshold n 2 := by
  have t : 4*((j:ℝ)+2)^2+66 ≤ level n := by
    have : 4*(j+2)^2+66 ≤ level n := by omega
    exact_mod_cast this
  rw [cast_level (by omega)] at t
  rw [mesh,div_lt_iff₀' (length_pos (show 2 ≤ n by omega))]
  change (j:ℝ) < actual n 2
  by_contra! b
  have c := actual_pos (large_second e) (by decide : 0 < 2)
  have q := pow_le_pow_left₀ (by positivity) (show actual n 2+2 ≤ (j:ℝ)+2 by linarith only [b]) 2
  linarith only [t,q,(mesh_second e).2]

theorem cut_right (e : 675000001 ≤ n) (a : level n ≤ 4*(j+2)^2+65) :
    threshold n 2 < mesh n j := by
  have t : (level n:ℝ) ≤ 4*((j:ℝ)+2)^2+65 := by exact_mod_cast a
  rw [cast_level (by omega)] at t
  rw [mesh,lt_div_iff₀' (length_pos (show 2 ≤ n by omega))]
  change actual n 2 < (j:ℝ)
  by_contra! b
  have q := pow_le_pow_left₀ (by positivity) (show (j:ℝ)+2 ≤ actual n 2+2 by linarith only [b]) 2
  linarith only [t,q,(mesh_second e).1]

theorem cut_iff (e : 675000001 ≤ n) (j : ℕ) :
    (threshold n 2 < mesh n j ↔ level n ≤ 4*(j+2)^2+65) ∧
    (mesh n j < threshold n 2 ↔ 4*(j+2)^2+65 < level n) ∧
    mesh n j ≠ threshold n 2 := by
  rcases lt_or_ge (4*(j+2)^2+65) (level n) with a|a
  · have t := cut_left e a
    exact ⟨iff_of_false (not_lt_of_gt t) a.not_ge,iff_of_true t a,t.ne⟩
  have t := cut_right e a
  exact ⟨iff_of_true t a,iff_of_false (not_lt_of_gt t) a.not_gt,t.ne'⟩

theorem nominal_mesh (hn : 2 ≤ n) (j : ℕ) :
    mesh n j < sample (junction 2) n ↔ 4*j^2 < level n := by
  have e := forecast_sq hn (by decide : 0 < 2)
  rw [junction_two] at e
  rw [mesh,div_lt_iff₀' (length_pos hn)]
  change (j:ℝ) < forecast n 2 ↔ _
  have t : (level n:ℝ)=4*(forecast n 2)^2 := by
    rw [cast_level (by omega)]
    linarith only [e]
  rw [← Nat.cast_lt (α:=ℝ) (m:=4*j^2),t,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have p := forecast_pos hn (by decide : 0 < 2)
  constructor
  · exact fun a => mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ a (by positivity) (by decide)) (by norm_num)
  intro a
  by_contra! b
  linarith only [a,pow_le_pow_left₀ p.le b 2]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
