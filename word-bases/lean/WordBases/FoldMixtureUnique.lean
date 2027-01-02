module
public import WordBases.FoldMixtureDeadline

/-! If a single correction minimizes every prefix, each step must choose the nearest feasible value to the preceding one. The first complete rise fixes the starting value. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem only_project (h : |z-y| ≤ 1/2)
    (p : |z-x| ≤ |project y x-x|) : z=project y x := by
  rw [project] at p ⊢
  rw [abs_le] at h p
  rcases le_total x (y-1/2) with a|a
  · have b : x ≤ y+1/2 := by linarith only [a]
    rw [min_eq_right b,max_eq_left a,abs_of_nonneg (by linarith only [a] : 0 ≤ y-1/2-x)] at p
    rw [min_eq_right b,max_eq_left a]
    linarith only [p,h]
  rcases le_total (y+1/2) x with b|b
  · have c : y-1/2 ≤ y+1/2 := by linarith
    rw [min_eq_left b,max_eq_right c,abs_of_nonpos (sub_nonpos.mpr b)] at p
    rw [min_eq_left b,max_eq_right c]
    linarith only [p,h]
  rw [min_eq_right b,max_eq_right a,sub_self,abs_zero] at p
  rw [min_eq_right b,max_eq_right a]
  linarith only [p]

theorem only_step (q : Tracks dft (n+1)) (h : 675000001 ≤ n)
    (a : dft n=follow n) (l : variation dft n=variation follow n)
    (r : variation dft (n+1)=variation follow (n+1)) :
    dft (n+1)=follow (n+1) := by
  have e := var_step dft h
  rw [a,l,r,var_step _ h,follow_next h] at e
  rw [follow_next h]
  exact only_project (q _ (by omega) le_rfl) e.ge

theorem only_follow (q : ∀ M : ℕ, Tracks dft M)
    (v : ∀ M : ℕ, 675000001 ≤ M → variation dft M=variation follow M)
    (h : 675000001 ≤ n) : dft n=follow n := by
  induction n, h using Nat.le_induction with
  | base =>
    have t := (first_endpoints le_rfl (q _) (v _ (by decide)).le).1
    rwa [start_number,← first_follow] at t
  | succ k p ih => exact only_step (q _) p ih (v k p) (v _ (by omega))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
