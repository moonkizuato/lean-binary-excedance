module
public import WordBases.FoldDiluteDegree

/-! The normalized defect at half weight is small for any optimizer with at least three marks. This controls all higher weights. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open Moment

structure Small (B n : ℕ) (z : ℝ) : Prop extends Regime B n z where
  tiny : ceiling B*cost B*z < 1

theorem Regime.half (h : Regime B n z) : Regime B n (z/2) := by
  have p := h.pos
  refine ⟨by positivity,h.bound,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : z/2 ≤ z) 2) (Nat.cast_nonneg _)) h.size
  linarith only [h.small]

theorem halve (x : ℝ) (r : ℕ) :
    ceiling r * term (x/4) r = term x r := by
  rw [ceiling,term,term,pow_mul,← mul_pow]
  congr 1
  ring

theorem half_scaled (n : ℕ) (z : ℝ) : scaled n (z/2) = scaled n z/4 := by
  unfold scaled
  ring

theorem scaled_half_bound (h : Regime B n z) (g : ls.length=n) (e : occupied ls=r+1)
    (hr : 2 ≤ r) :
    2^(2*occupied ls)*mass (z/2) ls ≤
      z^2*(term (scaled n z) r+ceiling r*cost B*z/2) := by
  have a := support_bound h.half g e hr
  rw [half_scaled] at a
  rw [e, show 2*(r+1)=2*r+2 by omega,pow_add]
  change ceiling r*2^2*_ ≤ _
  refine (mul_le_mul_of_nonneg_left a (mul_nonneg (ceiling_pos r).le (sq_nonneg _))).trans_eq ?_
  conv_rhs => rw [← halve (scaled n z) r]
  ring

theorem index_bound (h : Small B n z) (hn : 2 ≤ n) (g : ls.length=n)
    (p : mass z ls=peak z n) (e : occupied ls=r+1) (hr : 2 ≤ r) : r ≤ B := by
  have a := support_bound h.toRegime g e hr
  have hz := h.pos
  have q := (end_floor hz hn)
  have ub : peak z n /z^2 ≤ term (scaled n z) r + cost B*z := by
    rw [← p,div_le_iff₀ (by positivity),mul_comm _ (z^2)]
    exact a
  have tiny : cost B*z < 1 := by
    linarith only [h.tiny,mul_le_mul_of_nonneg_right (one_le_ceiling B) (mul_pos (cost_pos B) hz).le]
  by_contra! f
  have hx := scaled_nonneg (show 1 ≤ n by omega) z
  have w := tail_le hx ((scaled_le h.toRegime).trans (Nat.cast_le.mpr f.le))
  linarith only [w,hx,tiny,q,ub]

theorem half_defect (h : Small B n z) (hn : 2 ≤ n) (g : ls.length=n)
    (p : mass z ls=peak z n) (a : 3 ≤ occupied ls) :
    2^(2*occupied ls)*mass (z/2) ls < 2*mass z ls := by
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ occupied ls by omega)
  have hr : 2 ≤ r := by omega
  have u := index_bound h hn g p e hr
  have f : ceiling r ≤ ceiling B :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2*r ≤ 2*B)
  have hx := scaled_nonneg (by omega : 1 ≤ n) z
  have hz := h.pos
  have w := ((envelope_formula hx).2.1 r hr).trans (envelope_lower h.toRegime hn)
  change term (scaled n z) r ≤ _ at w
  refine (scaled_half_bound h.toRegime g e hr).trans_lt ?_
  rw [p,mul_comm (2:ℝ) (peak z n),← lt_div_iff₀' (pow_pos hz 2),mul_div_right_comm (peak z n) 2 (z^2)]
  linarith only [w,end_floor hz hn,hx,h.tiny,
    mul_le_mul_of_nonneg_right f (mul_pos (cost_pos B) hz).le]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
