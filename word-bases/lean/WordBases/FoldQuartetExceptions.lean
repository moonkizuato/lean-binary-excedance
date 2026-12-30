module
public import WordBases.FoldQuartetLocal

/-! Both ends use the same middle cut. Only one side can use any exceptional states. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

abbrev lowCount (s i j : ℕ) := #{p ∈ valid s j | ¬past i p}
abbrev highCount (s i j : ℕ) := #{p ∈ SparseEnds.cut s i | ¬ready j p}

theorem scarce (g : 0 < #(Correction.core s i j)) :
    lowCount s i j + highCount s i j ≤ 2*loss s i j := by
  have x : {p ∈ valid s j | ¬past i p} =
      {p ∈ antidiagonal s | ready j p ∧ ¬past i p} := by
    ext p
    simp only [valid,mem_filter,and_assoc]
  rcases le_or_gt s (i+j) with t|t
  · have e : highCount s i j=0 := by
      unfold highCount
      rw [filter_false_of_mem]
      · rfl
      intro p hp
      simp only [SparseEnds.cut,mem_filter,mem_antidiagonal,past] at hp
      unfold ready
      omega
    rw [e,add_zero,lowCount,x]
    exact (exceptions g).2
  have e : lowCount s i j=0 := by
    unfold lowCount
    rw [x,filter_false_of_mem]
    · rfl
    intro p hp
    rw [mem_antidiagonal] at hp
    unfold ready past
    omega
  rw [e,zero_add]
  exact (exceptions g).1

theorem shared (p : 21/10 < x) (q : 21/10 < y)
    (g : u+v ≤ 2*C) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ C) :
    y*u+x*v+C/5 ≤ x*y*C := by
  rcases le_total x y with t|t
  · have d : 2*y+1/5 ≤ x*y := by
      linarith only [mul_pos (sub_pos.mpr p) (sub_pos.mpr q),p,q]
    linarith only [mul_le_mul_of_nonneg_right d hc,mul_le_mul_of_nonneg_right t hv,
      mul_le_mul_of_nonneg_left g (show 0 ≤ y by linarith only [q])]
  have d : 2*x+1/5 ≤ x*y := by
    linarith only [mul_pos (sub_pos.mpr p) (sub_pos.mpr q),p,q]
  linarith only [mul_le_mul_of_nonneg_right d hc,mul_le_mul_of_nonneg_right t hu,
    mul_le_mul_of_nonneg_left g (show 0 ≤ x by linarith only [p])]

theorem outer_cost (h : Zone n z) (p : 21/10 < x) (q : 21/10 < y)
    (hu : x ≤ u) (hv : y ≤ v) (b : 21/10 < C) :
    x*y*C+4*z*(y*(u-x)+x*(v-y))+2*((u-x)+(v-y)) ≤ u*v*C := by
  have t : 0 ≤ C-4*z-1 := by linarith only [b,h.low]
  have r : 0 ≤ C := by linarith only [b]
  have j := sub_nonneg.mpr hu
  have k := sub_nonneg.mpr hv
  have a : 2 ≤ y*(C-4*z) := by
    linarith only [q,mul_nonneg (show 0 ≤ y by linarith only [q]) t]
  have d : 2 ≤ x*(C-4*z) := by
    linarith only [p,mul_nonneg (show 0 ≤ x by linarith only [p]) t]
  linarith only [mul_le_mul_of_nonneg_right a j,mul_le_mul_of_nonneg_right d k,
    mul_nonneg (mul_nonneg j k) r]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
