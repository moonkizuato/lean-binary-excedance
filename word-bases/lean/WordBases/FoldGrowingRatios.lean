module
public import WordBases.FoldGrowingSwitch

/-! Elementary bounds on the powers that govern the limiting crossings. No estimate of the exponential constant is needed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def ratio (r : ℕ) := ((r:ℝ)+1)/r

theorem ratio_one (hr : 0 < r) : 1 ≤ ratio r := by
  have p : (0:ℝ) < r := by exact_mod_cast hr
  exact (one_le_div p).mpr (by linarith)

theorem ratio_pos (hr : 0 < r) : 0 < ratio r :=
  zero_lt_one.trans_le (ratio_one hr)

theorem ratio_rise (hr : 0 < r) : ratio r ^ r ≤ ratio (r+1) ^ (r+1) := by
  have p := weighted (ratio_pos hr) (ratio_pos (by omega : 0 < r+1)).le r
  have e : ((r:ℝ)+1)*ratio (r+1)-(r:ℝ)*ratio r=1 := by
    unfold ratio
    push_cast
    field_simp
    ring
  rwa [e,one_mul] at p

theorem ratio_low (hr : 0 < r) : 2 ≤ ratio r ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [ratio]
  | succ r h ih => exact ih.trans (ratio_rise h)

theorem ratio_fall (hr : 0 < r) :
    ratio (r+1) ^ (r+1+1) ≤ ratio r ^ (r+1) := by
  have a := ratio_pos hr
  have b₀ := ratio_pos (show 0 < r+1 by omega)
  have p := weighted (inv_pos.mpr a) (inv_nonneg.mpr b₀.le) (r+1)
  have e : ((↑(r+1:ℕ):ℝ)+1)*(ratio (r+1))⁻¹-↑(r+1:ℕ)*(ratio r)⁻¹=1 := by
    simp only [ratio,inv_div,Nat.cast_succ]
    field_simp
    ring
  rw [e,one_mul,inv_pow,inv_pow] at p
  exact (inv_le_inv₀ (by positivity) (by positivity)).mp p

theorem ratio_five (hr : 5 ≤ r) : ratio r ^ (r+1) ≤ 3 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [ratio]
  | succ r h ih => exact (ratio_fall (by omega : 0 < r)).trans ih

theorem ratio_high (hr : 0 < r) : ratio r ^ r ≤ 3 := by
  rcases lt_or_ge r 5 with q₁|q₁
  · have h : r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> norm_num [ratio]
  exact (pow_le_pow_right₀ (ratio_one hr) (by omega : r ≤ r+1)).trans (ratio_five q₁)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
