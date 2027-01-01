module
public import WordBases.FoldGrowingWinners

/-! A multiplicative estimate valid on the whole polynomial window, even when the limiting maximum is large. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem Light.mass_upper (p : Light n z) (hn : 2 ≤ n) (f : ls.length=n) :
    mass z ls / z^2 ≤ (1+17*z)*envelope (scaled n z) := by
  have hx := scaled_nonneg (by omega : 1 ≤ n) z
  have e := (roof_pos hx).trans_le (roof_le hx)
  have hz := p.pos
  rw [div_le_iff₀' (pow_pos hz _)]
  rcases le_or_gt (occupied ls) 2 with h|h
  · have a := (sparse hz hn f h).1
    rw [ends_mass z hn] at a
    exact a.trans (mul_le_mul_of_nonneg_left ((envelope_formula hx).1.trans
      (le_mul_of_one_le_left e.le (by linarith only [hz]))) (sq_nonneg _))
  have hr : 2 ≤ occupied ls-1 := by omega
  have u₀ := p.original f (show occupied ls=(occupied ls-1)+1 by omega) hr
  refine u₀.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg z))
  have m₀ : max (term (scaled n z) (occupied ls-1)) (envelope (scaled n z)/2) ≤
      envelope (scaled n z) :=
    max_le (((roof_spec hx).1 _).trans (roof_le hx)) (by linarith only [e])
  linarith only [m₀]

theorem relative_envelope (p : Light n z) (hn : 2 ≤ n) :
    1 ≤ peak z n/z^2/envelope (scaled n z) ∧
    peak z n/z^2/envelope (scaled n z) ≤ 1+17*z := by
  obtain ⟨ls,f,g⟩ := (peak_spec p.pos n).2.2
  have hx := scaled_nonneg (by omega : 1 ≤ n) z
  have e := (roof_pos hx).trans_le (roof_le hx)
  refine ⟨(one_le_div e).mpr (p.envelope_lower hn),(div_le_iff₀ e).mpr ?_⟩
  rw [← g]
  exact p.mass_upper hn f

theorem Light.gain (p : Light n z) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (h : branch (scaled n z) r=envelope (scaled n z)) :
    envelope (scaled n z)+z ≤ peak z n/z^2 := by
  have hx := scaled_nonneg (by omega : 1 ≤ n) z
  have v := relevant hx (((envelope_spec hx).1 1).trans h.ge)
  rw [← h,later _ hr]
  exact p.peak_above (v.resolve_left (by omega)).2.le hr

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
