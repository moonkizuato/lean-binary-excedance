module
public import WordBases.FoldDilutePattern

/-! Round all but the first gap upward. The first gap remains positive, and its loss is paid for by the two single-row entries. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open SparseEnds

theorem small_index (h : Regime B n z) (hr : (r:ℝ) ≤ scaled n z) :
    ((r:ℝ)+1)*z ≤ 1 := by
  have b : (r:ℝ) ≤ B := by
    refine hr.trans (le_trans ?_ h.size)
    exact mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)-1 ≤ n) (sq_nonneg _)
  have p := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) (2*B)
  rw [show (1:ℝ)+1=2 by norm_num] at p
  push_cast at p
  have l : (r:ℝ)+1 ≤ ceiling B := by
    unfold ceiling
    linarith [Nat.cast_nonneg (α:=ℝ) B]
  linarith only [h.small,mul_le_mul_of_nonneg_right l h.pos.le]

theorem room_for_gaps (h : Regime B n z) (e : (r:ℝ) ≤ scaled n z) :
    r*r+1 ≤ n := by
  have a : (r:ℝ)*z^2 ≤ 1 := by
    linarith only [h.low,h.pos,sq_nonneg z,mul_le_mul_of_nonneg_right (small_index h e) h.pos.le]
  have b : (r:ℝ)*r ≤ (n:ℝ)-1 := by
    apply le_of_mul_le_mul_right _ (pow_pos h.pos 2)
    rw [scaled] at e
    linarith only [e,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) r)]
  have c : (r:ℝ)*r+1 ≤ n := by linarith only [b]
  exact_mod_cast c

theorem integer_gaps (hr : 0 < r) (h : r*r+1 ≤ n) :
    ∃ d k : ℕ, 0 < d ∧ 0 < k ∧ n=d+k*(r-1)+1 ∧ n-1 ≤ k*r ∧ k ≤ d+r := by
  let q := (n-1)/r
  have b : q*r ≤ n-1 := Nat.div_mul_le_self _ _
  have c : n-1 < (q+1)*r := by
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  have l : r ≤ q := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have p : (q+1)*(r-1)+(q+1)=q*r+r := by
    rw [← Nat.mul_succ, show (r-1).succ = r by omega, Nat.succ_mul]
  exact ⟨n-1-(q+1)*(r-1),q+1,by omega,by omega,by omega,c.le,by omega⟩

theorem gap_credit (h : Regime B n z) (e : (r:ℝ) ≤ scaled n z)
    (p : k ≤ d+r) : (k:ℝ)*z^2+z ≤ rate z d := by
  have c : (k:ℝ) ≤ d+(r:ℝ) := by exact_mod_cast p
  unfold rate
  linarith only [mul_le_mul_of_nonneg_right (small_index h e) h.pos.le,
    mul_le_mul_of_nonneg_right c (sq_nonneg z)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
