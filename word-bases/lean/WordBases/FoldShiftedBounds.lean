module
public import WordBases.FoldShiftedRounding

/-! Quadratic accuracy for every winning rank above the endpoint phase, with explicit rank dependent constants. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem lower_bound (h : Regime B n z) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (e : (r:ℝ) ≤ scaled n z) :
    term (scaled n z+4*z) r ≤ peak z n/z^2 + errorLower B r*z^2 := by
  obtain ⟨d,k,hd,hk,g,u,p⟩ := integer_gaps (by omega : 0 < r) (room_for_gaps h e)
  have v := per_gap h hn hr e g hk u p
  exact v.trans (add_le_add
    (witness_rank h.pos hd hk (r-2) (by rw [show r-2+1=r-1 by omega];exact g)) le_rfl)

theorem peak_above_two (h : Small B n z) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (w : Wins n z r) : (r:ℝ) < scaled n z := by
  by_contra! b
  have a := tail_le (scaled_nonneg (by omega : 1 ≤ n) z) b
  have g := wins_gap h.toRegime hn w 1
  rw [first,later _ hr] at g
  linarith only [h.tiny,a,g,scaled_nonneg (by omega : 1 ≤ n) z,
    mul_le_mul_of_nonneg_right (one_le_ceiling B) (mul_pos (cost_pos B) h.pos).le]

theorem three_upper (hz : 0 < z) (low : z ≤ 1/32) (hn : 3 ≤ n)
    (w : Wins n z 2) :
    peak z n/z^2 ≤ term (scaled n z+4*z) 2 := by
  obtain ⟨ls,g,f,d⟩ := w
  have a := (triple_exact hz low hn g d f).2
  have b := (centered z hn).2
  have c := scaled_nonneg (by omega : 1 ≤ n) z
  have p : 0 ≤ scaled n z+4*z-2*z^2 := by nlinarith
  have t := pow_le_pow_left₀ p (by linarith only [sq_nonneg z] :
    scaled n z+4*z-2*z^2 ≤ scaled n z+4*z) 2
  rw [a,term]
  push_cast
  linarith only [b,t]

def error (B r : ℕ) := errorLower B r+errorUpper B r

theorem error_pos (B r : ℕ) : 0 < error B r :=
  add_pos (errorLower_pos ..) (errorUpper_pos ..)

theorem corrected (h : Fine B n z) (low : z ≤ 1/32) (hn : 3 ≤ n)
    (hr : 2 ≤ r) (w : Wins n z r) :
    |peak z n/z^2-branch (scaled n z+4*z) r| ≤ error B r*z^2 := by
  have n₂ : 2 ≤ n := by omega
  have l := lower_bound h.toRegime n₂ hr (peak_above_two h.toSmall n₂ hr w).le
  rw [later _ hr,error]
  have a := mul_nonneg (errorUpper_pos B r).le (sq_nonneg z)
  have b := mul_nonneg (errorLower_pos B r).le (sq_nonneg z)
  refine abs_le.mpr ⟨by linarith only [a,l],?_⟩
  rcases eq_or_lt_of_le hr with e|e
  · subst r
    linarith only [three_upper h.pos low hn w,a,b]
  linarith only [upper h n₂ e w,b]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
