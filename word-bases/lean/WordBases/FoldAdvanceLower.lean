module
public import WordBases.FoldAdvanceEntry
public import WordBases.FoldAdvancePower

/-! The rounded word has a uniform relative error. All rounding losses of first order cancel, including the accumulation at the first gap. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem gap_sum (z : ℝ) (hr : 2 ≤ r) (g : n=d+k*(r-1)+1) :
    (r:ℝ)*(shifted n z/r-k*z^2)=rate z d+rate z k-2*(k*z^2)+2*z^2 := by
  have p : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have e : (n:ℝ)=d+(k:ℝ)*(r-1)+1 := by
    rw [g,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_one]
  rw [mul_sub,mul_div_cancel₀ _ p.ne',shifted,scaled,e,rate,rate]
  ring

theorem gap_cost (z : ℝ) (g : n=d+k*(r-1)+1) (q : n-1 ≤ k*r) (hr : 2 ≤ r) :
    rate z d+rate z k-2*(k*z^2)+2*z^2 ≤ 4*z := by
  have a := Nat.cast_le (α:=ℝ) |>.mpr q
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,Nat.cast_mul] at a
  have p : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [← gap_sum z hr g,mul_sub,mul_div_cancel₀ _ p.ne',shifted,scaled]
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg z)]

theorem lower_shift (p : Light n z) (hr : 2 ≤ r) (e : 2*(r:ℝ) ≤ scaled n z) :
    (1-5*z^2)*term (shifted n z) r ≤ peak z n/z^2 := by
  have t : (r:ℝ) ≤ scaled n z := by linarith only [e,Nat.cast_nonneg (α:=ℝ) r]
  obtain ⟨d,k,hd,hk,g,q,h⟩ := integer_gaps (by omega : 0 < r) (p.room_for_gaps t)
  have a : (k:ℝ)*z^2 ≤ rate z d :=
    (le_add_of_nonneg_right p.pos.le).trans (p.gap_credit t h)
  have b : (k:ℝ)*z^2 ≤ rate z k :=
    (le_add_of_nonneg_right p.pos.le).trans (p.gap_credit t (by omega))
  have x : 2 ≤ shifted n z/r := by
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < r by omega) : (0:ℝ) < r)]
    exact e.trans (scaled_le_shifted n p.pos)
  have d₀ := gap_sum z hr g
  have g₀ := gap_cost z g q hr
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show m+2-1=m+1 by omega] at g
  rw [Nat.cast_add,Nat.cast_ofNat] at d₀
  rw [Nat.cast_add,Nat.cast_ofNat] at x
  rw [term,Nat.cast_add,Nat.cast_ofNat]
  exact (round_product p.pos x (by positivity) m a b d₀ g₀).trans
    (witness_rank p.pos hd hk m g)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
