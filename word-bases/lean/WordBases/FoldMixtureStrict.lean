module
public import WordBases.FoldMixtureInterior

/-! The cost for strict fitting has the same infimum as for arbitrary half ties. One perturbation works on the entire infinite sequence. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem inside_step (h : 675000001 ≤ n) (p : 0 < u) (q : u ≤ 1) :
    variation (inside u) (n+1)-variation (inside u) n ≤
      variation follow (n+1)-variation follow n+
      |inside u n-follow n|+(u/((n:ℝ)+1)-u/((n:ℝ)+1+1)) := by
  rw [var_step _ h,var_step _ h]
  have a := inside_close (by omega : 675000001 ≤ n+1) p q
  rw [Nat.cast_succ] at a
  have b := abs_sub_le (follow (n+1)) (follow n) (inside u n)
  rw [abs_sub_comm (follow n)] at b
  exact (abs_sub_le _ (follow (n+1)) _).trans (by linarith only [a,b])

theorem inside_total (h : 675000001 ≤ M) (p : 0 < u) (q : u ≤ 1) :
    variation (inside u) M + |inside u M-follow M| ≤
      variation follow M+2*(u/675000001-u/((M:ℝ)+1)) := by
  induction M, h using Nat.le_induction with
  | base =>
    have e := inside_close (by decide : 675000001 ≤ 675000001) p q
    rw [Nat.cast_ofNat] at e
    simp only [variation,Ico_self,sum_empty,zero_add,Nat.cast_ofNat]
    linarith only [e,abs_nonneg (inside u 675000001-follow 675000001)]
  | succ m h ih =>
    have a := inside_close (by omega : 675000001 ≤ m+1) p q
    rw [Nat.cast_succ] at a ⊢
    linarith only [a,ih,inside_step h p q]

theorem strict_approach (v : 0 < u) :
    ∃ f : ℕ → ℝ, ∀ n : ℕ, 675000001 ≤ n →
      |f n-targetShift n| < 1/2 ∧ variation f n < variation follow n+u ∧
      ∀ g : ℕ → ℤ, Near f g → g n=count3 n := by
  let a := min u 1
  have p : 0 < a := lt_min v (by norm_num)
  have q : a ≤ 1 := min_le_right _ _
  have e : a ≤ u := min_le_left _ _
  refine ⟨inside a,fun n h => ⟨inside_strict h p q,?_,
    fun _ b => strict_hits h (inside_strict h p q) b⟩⟩
  have t : 0 ≤ a/((n:ℝ)+1) := by positivity
  linarith only [inside_total h p q,e,t,v,abs_nonneg (inside a n-follow n)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
