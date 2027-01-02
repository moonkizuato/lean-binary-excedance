module
public import WordBases.FoldMixtureStrict

/-! A trajectory not touching the two specified ends at the first rise pays an irreversible excess, even if the terminal cell is incomplete. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def gap (f : ℕ → ℝ) :=
  targetShift (beginCell 67500)+1/2-f (beginCell 67500)+
  (f (endBlock 67500)-(targetShift (endBlock 67500)-1/2))

theorem start_number : beginCell 67500=675000001 := by decide
theorem turn_number : endBlock 67500=675000003 := by decide

theorem gap_first (f : ℕ → ℝ) :
    gap f+variation follow (endBlock 67500) ≤ variation f (endBlock 67500) := by
  have b : 67500 ≤ (67500:ℕ) := le_rfl
  have h := begin_bound b
  have p := (begin_before 67500).le
  have d := (abs_le.mp (var_change f h p)).2
  have r := (rise_run h p (fun _ => up b)).2
  rw [turn_up b,start_turn b] at r
  have u : variation follow (beginCell 67500)=0 := by rw [start_number];simp [variation]
  unfold gap
  linarith only [r,d,u,var_nonneg f (beginCell 67500)]

theorem gap_base (p : endBlock 67500 ≤ n) (u : n ≤ beginCell (67500+1))
    (q : Tracks dft n) : gap dft+variation follow n ≤ variation dft n := by
  linarith only [gap_first dft,fall_compare le_rfl p u q]

theorem gap_complete (h : 67501 ≤ m) (q : Tracks dft (beginCell m)) :
    gap dft+variation follow (beginCell m) ≤ variation dft (beginCell m) := by
  induction m, h using Nat.le_induction with
  | base => exact gap_base (block_end le_rfl).le le_rfl q
  | succ k p ih =>
    have r := cells_mono (Nat.le_succ k)
    linarith only [ih (tracks_mono q r),from_left (by omega : 67500 ≤ k) r le_rfl q]

theorem gap_cost (h : 675000003 ≤ M) (q : Tracks dft M) :
    gap dft+variation follow M ≤ variation dft M := by
  obtain ⟨a,b,c⟩ := covering_cell (by omega : 675000001 ≤ M)
  rcases eq_or_lt_of_le a with e|e
  · rw [← e] at c
    exact gap_base (by rw [turn_number];exact h) c q
  linarith only [gap_complete e (tracks_mono q b),from_left a b c q]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
