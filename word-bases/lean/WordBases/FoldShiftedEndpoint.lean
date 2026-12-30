module
public import WordBases.FoldShiftedFirst

/-! The first transition lies strictly between two explicit quadratic corrections for every admissible tie. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem endpoint_residual (s : Switch n 1 z) (low : z ≤ 1/32) (hn : 3 ≤ n) :
    0 ≤ balanceDefect (scaled n z) z ∧ balanceDefect (scaled n z) z ≤ z^4 := by
  obtain ⟨a,b⟩ := centered z hn
  rw [endpoint_tie s low hn] at a b
  unfold balanceDefect
  exact ⟨by linarith only [b],by linarith only [a]⟩

theorem endpoint_large (p : 0 < z) (low : z ≤ 1/32) (h : 0 ≤ x)
    (e : 0 ≤ balanceDefect x z) : 5 < x := by
  by_contra! t
  have a : 0 ≤ x+4*z-2*z^2 := by nlinarith
  have b : x+4*z-2*z^2 ≤ x+1/8 := by linarith only [low,sq_nonneg z]
  unfold balanceDefect at e
  linarith only [e,pow_le_pow_left₀ a b 2,mul_le_mul_of_nonneg_right t h,t]

theorem endpoint_shift (s : Switch n 1 z) (low : z ≤ 1/32) (hn : 3 ≤ n) :
    2*z^2 < scaled n z+initial*z-junction 1 ∧
      scaled n z+initial*z-junction 1 < 4*z^2 := by
  obtain ⟨a,b⟩ := endpoint_residual s low hn
  have x := endpoint_large s.pos low (scaled_nonneg (by omega : 1 ≤ n) z) a
  have p := s.pos
  let y := scaled n z+junction 1-4+(8-initial)*z
  have l : scaled n z+1 < y := by
    unfold y
    nlinarith [small_junction.1,initial_bounds.2]
  have u : y < scaled n z+2+1/16 := by
    unfold y
    nlinarith [small_junction.2,initial_bounds.1]
  have g : 0 < y := by linarith
  have k := initial_identity_shifted (scaled n z) z
  change (scaled n z+initial*z-junction 1)*y=_ at k
  have h : 2*y < 4*scaled n z-16/3+16*z-4*z^2 := by nlinarith
  have t : 4*scaled n z-16/3+16*z-4*z^2+z^2 < 4*y := by linarith [sq_nonneg z]
  constructor
  · apply lt_of_mul_lt_mul_right _ g.le
    linarith only [a,k,mul_lt_mul_of_pos_right h (pow_pos p 2)]
  apply lt_of_mul_lt_mul_right _ g.le
  linarith only [b,k,mul_lt_mul_of_pos_right t (pow_pos p 2)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
