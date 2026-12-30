module
public import WordBases.FoldPeakRows

/-! Checking the three initial lengths of each lag estimate by exact coefficient signs. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

set_option maxHeartbeats 1600000 in
theorem Zone.row_initial (h : Zone z) (r : Row) :
    Saving z 4 (row z 4 r) ∧ Saving z 5 (row z 5 r) ∧
    Saving z 6 (row z 6 r) := by
  have hx : 0 < z-17/20 := sub_pos.mpr h.base
  generalize he : z - 17/20 = x at hx
  rw [show z=17/20+x by linarith]
  refine ⟨⟨le_of_lt ?_,?_⟩,⟨le_of_lt ?_,?_⟩,⟨le_of_lt ?_,?_⟩⟩
  all_goals rcases r with ⟨_|_, _|_, _|_⟩
  all_goals
    norm_num [row,cap,D,A]
    apply sub_pos.mp
    ring_nf
    positivity

theorem Zone.row_saving (h : Zone z) (e : 4 ≤ n) (r : Row) :
    Saving z n (row z n r) := by
  obtain ⟨h₄,h₅,h₆⟩ := h.row_initial r
  rcases eq_or_lt_of_le e with p|p
  · exact p ▸ h₄
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 5≤n by omega)
  clear e p
  induction m using Nat.twoStepInduction with
  | zero => exact h₅
  | one => exact h₆
  | more m ih jh =>
    rw [show m+2+5=m+5+2 by omega]
    rw [show m+1+5=m+5+1 by omega] at jh
    exact (Saving.next h.pos ih jh).down h.pos (h.row_step (by omega) r)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
