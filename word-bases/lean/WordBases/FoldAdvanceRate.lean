module
public import WordBases.FoldAdvanceTranslate

/-! The normalized advance is close to two, with a uniform estimate that tends to zero below the fifth-root scale. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem signed (hr : 2 ≤ r) (e : size r ≤ n) :
    |travel n r-2| < 8*((r:ℝ)+2)^2*threshold n r := by
  have h : 0 < r := by omega
  have hn := size_two e
  have hy := (cubic_switch h e).1.pos
  obtain ⟨hz,g⟩ := sample_spec (junction_pos h) hn
  have a := cubic_location h e
  have b := (margin_at_switch hr a).2
  exact translate hn hy hz b (by rw [g];exact (abs_lt.mp a).2)
    hr (by rw [g];exact location hr e)

theorem squared (hr : 2 ≤ r) (e : size r ≤ n) :
    ((n:ℝ)-1)*(travel n r-2)^2 < 192*((r:ℝ)+2)^5 := by
  have h : 0 < r := by omega
  have a := (abs_lt.mp (cubic_location h e)).2
  have b := junction_high h
  have l : (2:ℝ) ≤ n := by exact_mod_cast size_two e
  have d : 0 < (n:ℝ)-1 := by linarith only [l]
  have u := pow_lt_pow_left₀ (signed hr e) (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at u
  have y : scaled n (threshold n r) ≤ 3*((r:ℝ)+2) := by linarith only [a,b]
  unfold scaled at y
  linarith only [mul_lt_mul_of_pos_left u d,mul_le_mul_of_nonneg_left y
    (show 0 ≤ ((r:ℝ)+2)^4 by positivity)]

theorem tolerance (hr : 2 ≤ r) (e : size r ≤ n) (hu : 0 < u)
    (a : 192*((r:ℝ)+2)^5 ≤ ((n:ℝ)-1)*u^2) : |travel n r-2| < u := by
  have l : (2:ℝ) ≤ n := by exact_mod_cast size_two e
  have d : 0 < (n:ℝ)-1 := by linarith only [l]
  have t := lt_of_mul_lt_mul_left ((squared hr e).trans_le a) d.le
  by_contra! bad
  have q := pow_le_pow_left₀ hu.le bad 2
  rw [sq_abs] at q
  exact t.not_ge q

theorem uniform (e : size k ≤ n) (hu : 0 < u)
    (a : 192*((k:ℝ)+2)^5 ≤ ((n:ℝ)-1)*u^2) :
    Segment n k ∧ ∀ r : ℕ, 2 ≤ r → r ≤ k → |travel n r-2| < u := by
  refine ⟨cubic_segment e,fun r hr g => tolerance hr ((size_mono g).trans e) hu ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr g) _) 5)
    (by norm_num)) a

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
