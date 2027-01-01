module
public import WordBases.FoldGrowingLower

/-! Any winning rank is close to the limiting maximum. A winner with at least three sites also passes the half-weight test. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem envelope_two (hx : 0 ≤ x) : 2 ≤ envelope x :=
  (le_add_of_nonneg_right hx).trans (envelope_formula hx).1

theorem Light.near (p : Light n z) (hn : 2 ≤ n) (win : Wins n z r) :
    (1-17*z)*envelope (scaled n z) ≤ branch (scaled n z) r := by
  obtain ⟨ls,f,e,c₀⟩ := win
  have h := p.envelope_lower hn
  have hx := scaled_nonneg (by omega : 1 ≤ n) z
  have ha : 0 < envelope (scaled n z) := by linarith only [envelope_two hx]
  have hz := p.pos
  rw [← e,le_div_iff₀' (pow_pos hz 2)] at h
  rcases le_or_gt r 1 with a|a
  · have q := (sparse hz hn f (by omega : occupied ls ≤ 2)).1
    have j := winner_min hz hn f e
    rw [show r=1 by omega,first]
    rw [ends_mass z hn] at q
    exact (mul_le_of_le_one_left ha.le (by linarith only [hz] : 1-17*z ≤ 1)).trans
      (le_of_mul_le_mul_left (h.trans q) (pow_pos hz _))
  have q := p.original f c₀ a
  have u := le_of_mul_le_mul_left (h.trans q) (pow_pos hz 2)
  have l : (1-17*z)*envelope (scaled n z) ≤
      max (term (scaled n z) r) (envelope (scaled n z)/2) := by linarith only [u]
  rw [later _ a]
  exact (le_max_iff.mp l).resolve_right (by
    have q₀ : 1/2 < 1-17*z := by linarith only [p.low]
    linarith only [mul_lt_mul_of_pos_right q₀ ha])

theorem Light.half_defect (p : Light n z) (hn : 2 ≤ n) (g : ls.length=n)
    (win : mass z ls=peak z n) (a : 3 ≤ occupied ls) :
    2^(2*occupied ls)*mass (z/2) ls < 2*mass z ls := by
  have hz := p.pos
  have hx := scaled_nonneg (by omega : 1 ≤ n) z
  have A₀ : 0 < envelope (scaled n z) := by linarith only [envelope_two hx]
  have R : 2 ≤ occupied ls-1 := by omega
  have h := p.envelope_lower hn
  rw [← win,le_div_iff₀' (pow_pos hz 2)] at h
  have g₀ := p.half g (show occupied ls=(occupied ls-1)+1 by omega) R
  have m₀ : max (term (scaled n z) (occupied ls-1)) (envelope (scaled n z)/2) ≤
      envelope (scaled n z) :=
    max_le (((roof_spec hx).1 _).trans (roof_le hx)) (by linarith only [A₀])
  have d : 77*z < 1 := by linarith only [p.low]
  refine g₀.trans_lt ?_
  have w₀ := add_lt_add_of_le_of_lt m₀ (mul_lt_of_lt_one_left A₀ d)
  linarith only [h,mul_lt_mul_of_pos_left w₀ (pow_pos hz 2)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
