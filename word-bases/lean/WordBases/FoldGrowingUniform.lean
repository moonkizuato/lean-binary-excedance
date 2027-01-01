module
public import WordBases.FoldGrowingTests
public import WordBases.FoldGrowingRoot

/-! Uniform location on an expanding segment and an explicit small-multiple condition for a prescribed tolerance. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem squared_error (hr : 0 < r) (e : size r ≤ n) :
    ((n:ℝ)-1)*(scaled n (threshold n r)-junction r)^2 < 7803*((r:ℝ)+2)^3 := by
  obtain ⟨_,_,g,h⟩ := cubic_switch hr e
  have u₀ := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at u₀
  have hn : (2:ℝ) ≤ n := by exact_mod_cast size_two e
  have f : scaled n (threshold n r) < 3*((r:ℝ)+2) := by
    linarith only [(abs_le.mp g).2,h,junction_high hr]
  have v := mul_lt_mul_of_pos_left f (show 0 < ((r:ℝ)+2)^2 by positivity)
  unfold scaled at v u₀ ⊢
  linarith only [v,mul_le_mul_of_nonneg_left u₀ (show 0 ≤ (n:ℝ)-1 by linarith only [hn])]

theorem uniform_scaled (e : size k ≤ n) (hu : 0 < u)
    (f : 7803*((k:ℝ)+2)^3 ≤ ((n:ℝ)-1)*u^2) (hr : 0 < r) (b₀ : r ≤ k) :
    |scaled n (threshold n r)-junction r| < u := by
  have a : (r:ℝ) ≤ k := by exact_mod_cast b₀
  have hn : (2:ℝ) ≤ n := by exact_mod_cast size_two e
  have v := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ r+2)
    (by linarith only [a] : (r:ℝ)+2 ≤ k+2) 3
  have q₀ := squared_error hr ((size_mono b₀).trans e)
  by_contra! bad
  have q₁ := pow_le_pow_left₀ hu.le bad 2
  rw [sq_abs] at q₁
  linarith only [f,v,q₀,mul_le_mul_of_nonneg_left q₁
    (show 0 ≤ (n:ℝ)-1 by linarith only [hn])]

theorem scaled_spacing (hr : 2 ≤ r) (e : size (r+1) ≤ n) :
    scaled n (threshold n r)+1 < scaled n (threshold n (r+1)) := by
  have a := cubic_location (by omega : 0 < r) ((size_mono (Nat.le_succ _)).trans e)
  have b₀ := cubic_location (by omega : 0 < r+1) e
  linarith only [(abs_lt.mp a).2,(abs_lt.mp b₀).1,junction_step hr]

theorem later_spacing (hr : 0 < r) (e : size (r+1) ≤ n) :
    scaled n (threshold n r)+1/4 < scaled n (threshold n (r+1)) := by
  rcases eq_or_lt_of_le (by omega : 1 ≤ r) with a|a
  · subst r
    have h := cubic_location (by decide : 0 < 1) ((size_mono (Nat.le_succ _)).trans e)
    have g := cubic_location (by decide : 0 < 2) e
    rw [junction_one] at h
    rw [junction_two] at g
    obtain ⟨_,q₀⟩ := root_spec (by decide : 0 < 2) (by norm_num : (0:ℝ) < 3)
    have v : root 2 3 < 7/4 := by nlinarith only [q₀]
    linarith only [(abs_lt.mp h).2,(abs_lt.mp g).1,v]
  linarith only [scaled_spacing a e]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
