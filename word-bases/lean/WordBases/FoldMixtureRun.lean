module
public import WordBases.FoldMixtureTrack

/-! Track the projected correction on a rising or falling segment. Its variation telescopes exactly, even if the initial value has not moved yet. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem var_step (f : ℕ → ℝ) (h : 675000001 ≤ n) :
    variation f (n+1)-variation f n=|f (n+1)-f n| := by
  rw [var_split f h (Nat.le_succ _)]
  simp

theorem rise_step (h : 675000001 ≤ n) (p : targetShift n ≤ targetShift (n+1)) :
    follow (n+1)=max (targetShift (n+1)-1/2) (follow n) := by
  have t := (abs_le.mp (follow_tracks n n h le_rfl)).2
  rw [follow_next h,project,min_eq_right (by linarith only [t,p] :
    follow n ≤ targetShift (n+1)+1/2)]

theorem fall_step (h : 675000001 ≤ n) (p : targetShift (n+1) ≤ targetShift n) :
    follow (n+1)=min (targetShift (n+1)+1/2) (follow n) := by
  have t := (abs_le.mp (follow_tracks n n h le_rfl)).1
  rw [follow_next h,project,max_eq_right (le_min (by linarith) (by linarith only [t,p]))]

theorem rise_run (h : 675000001 ≤ i) (p : i ≤ j)
    (q : ∀ n : ℕ, i ≤ n → n < j → targetShift n ≤ targetShift (n+1)) :
    follow j=max (targetShift j-1/2) (follow i) ∧
    variation follow j-variation follow i=follow j-follow i := by
  induction j, p using Nat.le_induction with
  | base =>
    have a := (abs_le.mp (follow_tracks i i h le_rfl)).1
    exact ⟨(max_eq_right (by linarith only [a] : targetShift i-1/2 ≤ follow i)).symm,by ring⟩
  | succ n r ih =>
    obtain ⟨a,b⟩ := ih (fun k u v => q k u (by omega))
    have c := q n r (Nat.lt_succ_self _)
    have d := rise_step (h.trans r) c
    refine ⟨?_,?_⟩
    · rw [d,a,← max_assoc,max_eq_left (by linarith only [c] :
        targetShift n-1/2 ≤ targetShift (n+1)-1/2)]
    have t : follow n ≤ follow (n+1) := d.symm ▸ le_max_right _ _
    have e := var_step follow (h.trans r)
    rw [abs_of_nonneg (sub_nonneg.mpr t)] at e
    linarith only [b,e]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
