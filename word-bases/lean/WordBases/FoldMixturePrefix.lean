module
public import WordBases.FoldMixtureCycle

/-! Sum the complete cycles and bound what is left at an arbitrary stopping length. The first length is included. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

def groupIndex (M : ℕ) := Nat.sqrt ((M-1)/108)

def sampleSize (M : ℕ) : ℝ := (M:ℝ)-675000000

theorem group_le (h : 1 ≤ M) : j ≤ groupIndex M ↔ cycle j ≤ M := by
  rw [groupIndex,Nat.le_sqrt,Nat.le_div_iff_mul_le (by decide : 0 < 108),cycle]
  rw [sq,mul_comm _ 108]
  omega

theorem group_range (h : 675000001 ≤ M) :
    2500 ≤ groupIndex M ∧ cycle (groupIndex M) ≤ M ∧ M < cycle (groupIndex M+1) := by
  have p := group_le (M:=M) (by omega : 1 ≤ M) (j:=2500)
  refine ⟨p.mpr (by norm_num [cycle];omega), (group_le (by omega : 1 ≤ M)).mp le_rfl,?_⟩
  exact lt_of_not_ge fun b =>
    Nat.not_succ_le_self _ ((group_le (by omega : 1 ≤ M)).mpr b)

theorem complete_error (h : 2500 ≤ j) (x : ℝ) :
    |err 675000000 (cycle j) x| ≤ 1 + 189*((j:ℝ)-2500) := by
  induction j, h using Nat.le_induction with
  | base =>
    have a := err_size (show 675000000 ≤ cycle 2500 by decide) x
    norm_num [cycle] at a ⊢
    exact a
  | succ j h ih =>
    have p : 675000000 ≤ cycle j :=
      (show 675000000 ≤ cycle 2500 by decide).trans (cycle_mono h)
    rw [err_add p (cycle_mono (Nat.le_succ _)),Nat.cast_succ]
    exact (abs_add_le ..).trans (by linarith only [ih,cycle_error h x])

theorem prefix_error (h : 675000001 ≤ M) (x : ℝ) :
    |err 675000000 M x| ≤ 406*(groupIndex M:ℝ) := by
  obtain ⟨a,b,c⟩ := group_range h
  have d : 675000000 ≤ cycle (groupIndex M) :=
    (show 675000000 ≤ cycle 2500 by decide).trans (cycle_mono a)
  rw [err_add d b]
  rw [cycle_gap] at c
  have v : (M:ℝ) ≤ cycle (groupIndex M)+216*(groupIndex M:ℝ)+108 := by exact_mod_cast c.le
  refine (abs_add_le ..).trans ?_
  linarith only [v,err_size b x,complete_error a x,Nat.cast_nonneg (α:=ℝ) (groupIndex M)]

theorem square_error (h : 675000001 ≤ M) (x : ℝ) :
    (tally 675000000 M x-sampleSize M*law x)^2 < 1600*(M:ℝ) := by
  have a := (group_range h).2.1
  have b : 108*(groupIndex M:ℝ)^2+1 ≤ M := by unfold cycle at a; exact_mod_cast a
  have c := pow_le_pow_left₀ (abs_nonneg _) (prefix_error h x) 2
  rw [sq_abs,err,Nat.cast_ofNat] at c
  unfold sampleSize
  linarith only [c,b,sq_nonneg (groupIndex M:ℝ)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
