module
public import WordBases.FoldMixtureWeight

/-! A complete cycle of twenty-seven cells starts at 108j²+1. Its error from the common distribution is bounded uniformly in the cycle number. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

def cycle (j : ℕ) := 108*j^2+1

theorem cycle_start (j : ℕ) : beginCell (27*j)=cycle j := by
  have a : 4*(27*j)^2=108*j^2*27 := by ring
  rw [beginCell,a,Nat.mul_div_cancel _ (by decide : 0 < 27),cycle]

theorem cycle_gap (j : ℕ) : cycle (j+1) = cycle j+216*j+108 := by
  unfold cycle
  ring

theorem cycle_mono (a : j ≤ k) : cycle j ≤ cycle k := by
  have := Nat.pow_le_pow_left a 2
  unfold cycle
  omega

theorem cells_mono (a : j ≤ k) : beginCell j ≤ beginCell k := by
  have := Nat.pow_le_pow_left a 2
  unfold beginCell
  omega

theorem cycle_sum (j k : ℕ) (x : ℝ) :
    (∑ i ∈ range k, tally (beginCell (27*j+i)) (beginCell (27*j+i+1)) x) =
      tally (cycle j) (beginCell (27*j+k)) x := by
  induction k with
  | zero =>
    rw [Nat.add_zero,cycle_start,sum_range_zero,tally,below,Ioc_self,filter_empty]
    simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.add_succ]
    have a := cells_mono (show 27*j ≤ 27*j+k by omega)
    rw [cycle_start] at a
    exact (tally_add a (cells_mono (Nat.le_succ _)) x).symm

theorem cycle_error (h : 2500 ≤ j) (x : ℝ) :
    |err (cycle j) (cycle (j+1)) x| ≤ 189 := by
  let f (i : ℕ) := tally (beginCell (27*j+i)) (beginCell (27*j+i+1)) x-
      (8*(j:ℝ)+4)*share (edge i) x
  have a : |∑ i ∈ range 27, f i| ≤ ∑ _i ∈ range 27, (7:ℝ) :=
    (abs_sum_le_sum_abs f _).trans (sum_le_sum fun _ i => one_cell h (mem_range.mp i) x)
  unfold f at a
  rw [sum_sub_distrib,cycle_sum,← mul_sum,← Nat.mul_succ,cycle_start,
      sum_const,card_range,nsmul_eq_mul] at a
  unfold err law
  rw [cycle_gap,abs_le]
  rw [cycle_gap,abs_le] at a
  push_cast at a ⊢
  constructor <;> linarith only [a]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
