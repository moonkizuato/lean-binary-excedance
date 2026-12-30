module
public import WordBases.FoldDiluteExplicit

/-! The gap of two neighboring branches controls the error in the switch location. The estimate holds at finite length under a regime test. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

theorem wins_gap (h : Regime B n z) (hn : 2 ≤ n) (g : Wins n z r) (k : ℕ) :
    branch (scaled n z) k ≤ branch (scaled n z) r+cost B*z := by
  obtain ⟨ls,f,p,t⟩ := g
  obtain ⟨i,_,e,u⟩ := active h hn f p
  rw [show i=r by omega] at u
  exact ((envelope_spec (scaled_nonneg (by omega : 1 ≤ n) z)).1 k).trans u

def factor (r : ℕ) : ℝ := (↑(r+1:ℕ):ℝ)^(r+1)

theorem factor_pos (r : ℕ) : 0 < factor r := by unfold factor; positivity

theorem separation (hr : 0 < r) (hx : 1 ≤ x) :
    |x-junction r| ≤ factor r * |branch x (r+1)-branch x r| := by
  rcases eq_or_lt_of_le (by omega : 1 ≤ r) with e|e
  · subst r
    have p : 0 < (x+junction 1-4)/4 := by linarith [small_junction.1]
    rw [initial_identity,abs_mul,abs_of_pos p,← mul_assoc]
    apply le_mul_of_one_le_left (abs_nonneg _)
    norm_num [factor]
    linarith [small_junction.1]
  have t : 0 < x := by linarith
  have p : 0 < x^r/factor r := div_pos (pow_pos t _) (factor_pos r)
  unfold factor at p
  rw [power_identity e,abs_mul,abs_of_pos p,← mul_assoc]
  apply le_mul_of_one_le_left (abs_nonneg _)
  change 1 ≤ factor r*(x^r/factor r)
  rw [mul_div_cancel₀ _ (factor_pos r).ne']
  exact one_le_pow₀ hx

theorem Switch.bound (s : Switch n r z) (h : Regime B n z) (hn : 2 ≤ n)
    (hr : 0 < r) (hx : 1 ≤ scaled n z) :
    |scaled n z - junction r| ≤ factor r*cost B*z := by
  have l := wins_gap h hn s.left (r+1)
  have u := wins_gap h hn s.right r
  rw [mul_assoc]
  refine (separation hr hx).trans (mul_le_mul_of_nonneg_left ?_ (factor_pos r).le)
  exact abs_le.mpr ⟨by linarith only [u],by linarith only [l]⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
