module
public import WordBases.FoldQuartetRound

/-! The exact four-site construction places the second transition strictly to the left of its translated prediction by a full unit on the smaller scale. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem triple_ceiling (h : Zone n z) (v : Wins n z 2) :
    peak z n/z^2 ≤ 9/4*mid n z^2 := by
  obtain ⟨ls,g,f,d⟩ := v
  have hn : 3 ≤ n := by have := h.len;omega
  rw [(triple_exact h.pos (by linarith [h.low]) hn g d f).2,mid]
  linarith only [(centered z hn).2]

theorem earlier (h : Zone n z) (v : Wins n z 2) :
    scaled n z+4*z-junction 2 < -(8/3)*z^2 := by
  have a : 8*z^2 ≤ mid n z^2*(9/4-mid n z) := by
    linarith only [useful_lower h,triple_ceiling h v]
  have u : 0 < 9/4-mid n z := pos_of_mul_pos_right
    (lt_of_lt_of_le (by have := h.pos;positivity) a) (sq_nonneg _)
  have p := pow_le_pow_left₀ (show 0 ≤ mid n z by linarith only [h.high])
    (show mid n z ≤ 9/4 by linarith only [u]) 2
  have w := mul_le_mul_of_nonneg_right p u.le
  rw [junction_two]
  unfold mid at a w
  linarith only [a,w,pow_pos h.pos 2]

theorem extra_unit (h : Zone n z) (s : Switch n 2 z) :
    z < probe n 2 (advance 2) ∧
    2+sample (junction 2) n < travel n 2 := by
  have a : 2 ≤ n := by have := h.len; omega
  have p := length_pos a
  have q := s.pos
  have f : advance 2=2 := by norm_num [advance,slope]
  have v := earlier h s.left
  obtain ⟨u,k⟩ := sample_spec (junction_pos (by decide : 0 < 2)) a
  have d : z < sample (junction 2) n := by
    apply scale_lt a u
    linarith only [k,v,q,sq_nonneg z]
  have g : sample (junction 2) n < 1/10 := by
    have r : (1000:ℝ) ≤ n := by
      by_contra! bad
      have l := h.left
      unfold scaled at l
      linarith only [l,h.square,mul_lt_mul_of_pos_right bad (pow_pos q 2),sq_nonneg z]
    apply scale_lt a (by norm_num)
    rw [k,junction_two,scaled]
    linarith only [r]
  let w := ((n:ℝ)-1)*(z+sample (junction 2) n)+advance 2
  have m : 0 < w := by unfold w;rw [f];positivity
  have t : offset n 2 z*w < -(139/10) := by
    have e := completed a (by decide : 0 < 2) z
    change _*w=_ at e
    rw [e,f,show slope 2=4 by norm_num [slope]]
    have r := h.left
    unfold scaled at r v ⊢
    linarith only [r,mul_lt_mul_of_pos_left v p]
  have b : sample (junction 2) n*w < 139/10 := by
    unfold w
    unfold scaled at k
    linarith only [f,k.trans junction_two,g,mul_lt_mul_of_pos_left d (mul_pos p u),
      congrArg (fun x => sample (junction 2) n*x) f]
  have r : offset n 2 z < -sample (junction 2) n := by
    apply lt_of_mul_lt_mul_right _ m.le
    linarith only [t,b]
  constructor
  · rw [offset_eq a] at r
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [r,u]
  rw [travel,s.value]
  unfold offset at r
  linarith only [r,f]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
