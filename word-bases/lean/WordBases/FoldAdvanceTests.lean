module
public import WordBases.FoldAdvanceLocation

/-! One-sided tests at arbitrary queried weights. Every coefficient is rational, including all limiting junctions at rank two and above. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem width_nonneg (r : ℕ) : 0 ≤ width r := by unfold width;positivity

theorem room (e : size r ≤ n) : width r ≤ (n:ℝ)-1 := by
  have q := length_span e
  unfold span at q
  unfold width
  linarith only [q,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sq_nonneg ((r:ℝ)+2)),
    sq_nonneg ((r:ℝ)+2)]

theorem before (hr : 2 ≤ r) (e : size r ≤ n)
    (a : shifted n z+width r*z^2 < junction r) : z < threshold n r := by
  have v := (abs_le.mp (location hr e)).1
  have hz := (cubic_switch (by omega : 0 < r) e).1.pos
  by_contra! bad
  have u := pow_le_pow_left₀ hz.le bad 2
  have d := width_nonneg r
  unfold shifted scaled at a v
  linarith only [v,a,bad,mul_le_mul_of_nonneg_left u d,
    mul_le_mul_of_nonneg_left u (d.trans (room e))]

theorem after (hr : 2 ≤ r) (e : size r ≤ n) (hz : 0 < z)
    (a : junction r+width r*z^2 < shifted n z) : threshold n r < z := by
  have v := (abs_le.mp (location hr e)).2
  by_contra! bad
  have u := pow_le_pow_left₀ hz.le bad 2
  unfold shifted scaled at a v
  linarith only [v,a,bad,mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (room e))]

theorem exact_sites (hr : 3 ≤ r) (e : size r ≤ n) (hz : 0 < z)
    (l₀ : junction (r-1)+width (r-1)*z^2 < shifted n z)
    (u₀ : shifted n z+width r*z^2 < junction r) : Only n z r :=
  (cubic_segment e).between (by omega) le_rfl hz
    (Or.inr (after (by omega) ((size_mono (by omega)).trans e) hz l₀)) (before (by omega) e u₀)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
