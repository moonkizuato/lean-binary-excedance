module
public import WordBases.FoldMixtureTurns

/-! One path minimizes total variation simultaneously for every stopping length. The comparison admits arbitrary competitor paths on just the finite sample. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem rise_compare (h : 67500 ≤ m) (p : beginCell m ≤ n) (r : n ≤ endBlock m)
    (q : Tracks dft n) :
    variation follow n-variation follow (beginCell m) ≤
      variation dft n-variation dft (beginCell m) := by
  rw [cheapest_rise (begin_bound h) p (start_turn h) (fun _ a b => up h a (b.trans_le r))]
  refine le_trans ?_ (competitor (begin_bound h) p q)
  apply max_le_max le_rfl
  linarith only [le_abs_self (targetShift n-targetShift (beginCell m))]

theorem fall_compare (h : 67500 ≤ m) (p : endBlock m ≤ n) (r : n ≤ beginCell (m+1))
    (q : Tracks dft n) :
    variation follow n-variation follow (endBlock m) ≤
      variation dft n-variation dft (endBlock m) := by
  have a := (begin_bound h).trans (begin_before m).le
  rw [cheapest_fall a p (turn_up h) (fun _ l b => down h l (b.trans_le r))]
  refine le_trans ?_ (competitor a p q)
  apply max_le_max le_rfl
  linarith only [neg_le_abs (targetShift n-targetShift (endBlock m))]

theorem from_left (h : 67500 ≤ m) (p : beginCell m ≤ n) (r : n ≤ beginCell (m+1))
    (q : Tracks dft n) :
    variation follow n-variation follow (beginCell m) ≤
      variation dft n-variation dft (beginCell m) := by
  rcases le_total n (endBlock m) with e|e
  · exact rise_compare h p e q
  linarith only [fall_compare h e r q,
    rise_compare h (begin_before m).le le_rfl (tracks_mono q e)]

theorem min_complete (h : 67500 ≤ m) (q : Tracks dft (beginCell m)) :
    variation follow (beginCell m) ≤ variation dft (beginCell m) := by
  induction m, h using Nat.le_induction with
  | base => rw [show beginCell 67500=675000001 by decide];simp [variation]
  | succ k p ih =>
    have r := cells_mono (Nat.le_succ k)
    linarith only [ih (tracks_mono q r),from_left p r le_rfl q]

theorem covering_cell (h : 675000001 ≤ M) :
    67500 ≤ tick M 2 ∧ beginCell (tick M 2) ≤ M ∧ M ≤ beginCell (tick M 2+1) := by
  obtain ⟨l,r⟩ := (second_cell M _).mp rfl
  unfold level at l r
  unfold beginCell
  exact ⟨tick_min h,by omega,by omega⟩

theorem optimal_tracking (h : 675000001 ≤ M) (q : Tracks dft M) :
    variation follow M ≤ variation dft M := by
  obtain ⟨a,b,c⟩ := covering_cell h
  linarith only [min_complete a (tracks_mono q b),from_left a b c q]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
