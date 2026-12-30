module
public import WordBases.FoldQuartetSymmetry

/-! On the symmetric family the score is cubic in the adjusted outer width. Compare two integers by factoring its difference. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def gain (W t x y : ℝ) := 3*(W-y)*(x+y)+(y-x)*(y+2*x)+2*t

theorem compare_score (z : ℝ) (e : n=a+b+a+1) (f : n=c+d+c+1) :
    score z a b a - score z c d c =
      (rate z a-rate z c)*gain (mid n z) (z^2) (rate z a) (rate z c) := by
  unfold gain
  linarith only [balanced_loss z e,balanced_loss z f]

theorem below (h : Zone n z) (ha : 0 < a) (e : n=a+b+a+1)
    (f : n=c+d+c+1) (le : rate z c ≤ mid n z) (lt : a < c) :
    score z a b a < score z c d c := by
  have p := rate_pos h.pos ha
  have g := rate_strict h.pos lt
  have u := p.trans g
  have q : 0 < gain (mid n z) (z^2) (rate z a) (rate z c) := by
    have := h.pos
    have := sub_nonneg.mpr le
    have := sub_pos.mpr g
    unfold gain
    positivity
  exact sub_neg.mp ((compare_score z e f).trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr g) q))

theorem above (h : Zone n z) (e : n=a+b+a+1) (f : n=c+d+c+1)
    (le : mid n z ≤ rate z c) (lt : c < a) :
    score z a b a < score z c d c := by
  have g := rate_strict h.pos lt
  have u : z^2 ≤ rate z a-rate z c := by
    have t : (c:ℝ)+1 ≤ a := by exact_mod_cast (show c+1 ≤ a by omega)
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg z)]
  have p : 2 < rate z c := h.high.trans_le le
  have q : gain (mid n z) (z^2) (rate z a) (rate z c) < 0 := by
    have r := mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ rate z a+rate z c by linarith only [p,g])
    have t := mul_lt_mul_of_pos_left
      (show 2 < rate z c+2*rate z a by linarith only [p,g]) (sub_pos.mpr g)
    unfold gain
    linarith only [u,r,t]
  exact sub_neg.mp ((compare_score z e f).trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr g) q))

def gapSize (n a : ℕ) := n-1-2*a

theorem slots (h : Zone n z) :
    0 < center n z ∧ 3 ≤ gapSize n (center n z) ∧
      ∀ a : ℕ, (a=center n z ∨ a=center n z+1) →
        0 < a ∧ 0 < gapSize n a ∧ n=a+gapSize n a+a+1 := by
  obtain ⟨l,u⟩ := center_bracket h
  obtain ⟨p,b,g,e⟩ := feasible h l u
  unfold gapSize
  exact ⟨p,by omega,fun a r => by omega⟩

theorem next_rate (z : ℝ) (a : ℕ) : rate z (a+1)=rate z a+z^2 := by
  unfold rate
  push_cast
  ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
