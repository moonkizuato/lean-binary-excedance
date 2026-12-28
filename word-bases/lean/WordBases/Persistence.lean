module
public import WordBases.TerminalSets

/-! A single local catalogue supplies coefficients at all greater heights.
All statements use counts of finite sets with a common length cap. -/
@[expose] public section
namespace WordBases.Pieces
open Multiplicity
variable {j k n L M : ℕ}

theorem choices_mono (j : ℕ) (le : L≤M) : choices j L ≤ choices j M :=
  Nat.add_le_add (local_mono le) (local_mono le)

theorem choices_lift (j L : ℕ) : choices j L ≤ choices (j+1) (L+1) := by
  have t (flag : Bool) := enlarge (b:=terminal flag j) (c:=terminal flag (j+1))
    (terminal_top flag j) (terminal_step flag j) L
  exact Nat.add_le_add (t false) (t true)

theorem choices_persist (j L r : ℕ) (room : L+r ≤ M) :
    choices j L ≤ choices (j+r) M := by
  refine le_trans ?_ (choices_mono _ room)
  clear room
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact ih.trans (choices_lift (j+r) (L+r))

theorem visible_rec (start : 2≤j) (room : j+3≤L) :
    (visible (j+3) L).ncard = (visible (j+2) L).ncard + (visible (j+1) L).ncard +
      (visible j L).ncard * choices j L := by
  obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  exact exact_step i L room

theorem visible_next (start : 4≤j) (room : j+1≤L) :
    (visible j L).ncard ≤ (visible (j+1) L).ncard := by
  obtain ⟨i,rfl⟩ : ∃ i, j=i+4 := ⟨j-4,by omega⟩
  rw [exact_step i L room]
  omega

theorem visible_extend (start : 4≤j) (stop : j≤k) (room : k≤L) :
    (visible j L).ncard ≤ (visible k L).ncard := by
  induction k,stop using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (ih (by omega)).trans (visible_next (by omega) room)

theorem visible_positive (size : 2≤j) (room : j+5≤L) :
    1 ≤ (visible j L).ncard := (witnesses_pos _).trans_le (witness_lower j size L room)

end WordBases.Pieces
