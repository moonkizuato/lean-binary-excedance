module
public import WordBases.FoldShiftedTaylor

/-! A weighted expansion at the upper rounded integer. Rounding all the interior gaps up loses only a quadratic term. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def errorLower (B r : ℕ) :=
  ((r:ℝ)+2)*((B:ℝ)+1)^(r-1)+16*((B:ℝ)+1)^(r-2)

theorem errorLower_pos (B r : ℕ) : 0 < errorLower B r := by
  unfold errorLower
  positivity

theorem rounded (hz : 0 < z) (hx : 0 < x) (hy : 0 ≤ y)
    (a : x ≤ (B:ℝ)+1) (b : y ≤ (B:ℝ)+1) (m : ℕ)
    (p : (m+2:ℝ)*(x-y) ≤ 4*z) (c : y^2+4*z*y ≤ u*v+((m:ℝ)+4)*y*z^2) :
    x^(m+2) ≤ u*v*y^m+errorLower B (m+2)*z^2 := by
  have l := two_powers hz hx hy m p
  have t := mul_le_mul_of_nonneg_right c (pow_nonneg hy m)
  have h := pow_le_pow_left₀ hy b (m+1)
  have f := pow_le_pow_left₀ hx.le a m
  have g := mul_le_mul_of_nonneg_right h
    (show 0 ≤ ((m:ℝ)+4)*z^2 by positivity)
  have q := mul_le_mul_of_nonneg_right f (sq_nonneg z)
  rw [pow_succ' y (m+1),pow_succ' y m] at l
  rw [pow_succ' y m] at g
  rw [errorLower,show m+2-1=m+1 by omega,show m+2-2=m by omega]
  push_cast
  linarith only [l,t,g,q]

theorem per_gap (h : Regime B n z) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (e : r ≤ scaled n z) (f : n=d+k*(r-1)+1) (hk : 0 < k)
    (q : n-1 ≤ k*r) (o : k ≤ d+r) :
    term (scaled n z+4*z) r ≤
      rate z d*rate z k*((k:ℝ)*z^2)^(r-2) + errorLower B r*z^2 := by
  have hz := h.pos
  have rp : (0:ℝ)<r := by positivity
  have x := scaled_nonneg (by omega : 1 ≤ n) z
  have g : scaled n z+4*z ≤ (B:ℝ)+1 := by linarith only [scaled_le h,h.low]
  have u := div_le_self (by positivity : 0 ≤ scaled n z+4*z)
    (show 1 ≤ (r:ℝ) by exact_mod_cast (by omega : 1 ≤ r))
  have a := Nat.cast_le (α:=ℝ) |>.mpr q
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,Nat.cast_mul] at a
  have t : (r:ℝ)*((scaled n z+4*z)/r-k*z^2) ≤ 4*z := by
    rw [mul_sub,mul_div_cancel₀ _ rp.ne',scaled]
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg z)]
  have l : k ≤ n := by
    have := Nat.mul_le_mul_left k (by omega : 1 ≤ r-1)
    rw [Nat.mul_one] at this
    omega
  have b := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr l) (sq_nonneg z)
  have d' : (k:ℝ) ≤ d+(r:ℝ) := by exact_mod_cast o
  have y : (k:ℝ)*z^2+2*z-((r:ℝ)+1)*z^2 ≤ rate z d := by
    rw [rate]
    linarith only [mul_le_mul_of_nonneg_right d' (sq_nonneg z)]
  have w := product_credit hz h.low (by positivity : 0 ≤ (k:ℝ)*z^2)
    (small_index h e) y (show rate z k=k*z^2+2*z-z^2 by rw [rate]; ring)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [term,show m+2-2=m by omega]
  rw [Nat.cast_add,Nat.cast_ofNat] at w t
  refine rounded hz (by positivity) (by positivity) (u.trans g) (by linarith only [b,h.size]) m ?_ ?_
  · push_cast;exact t
  linarith only [w]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
