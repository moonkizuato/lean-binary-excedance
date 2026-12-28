module
public import WordBases.VisibleExact

/-! A uniform lower bound for distinct, length-bounded, unordered bases.
The proof uses no global finiteness or completeness hypothesis. -/
@[expose] public section
namespace WordBases.Pieces
open Multiplicity

theorem choices_lower (j L : ℕ) (hj : 2≤j) (room : j+8≤L) : 15 ≤ choices j L := by
  have a := (seven_local j).trans (local_mono (M:=L) room)
  have b := (eight_local (m:=j) (by omega)).trans (local_mono (M:=L) (by omega))
  unfold choices
  omega

theorem visible_step (n L : ℕ) (room : n+10≤L) :
    (visible (n+4) L).ncard + (visible (n+3) L).ncard +
      15 * (visible (n+2) L).ncard ≤ (visible (n+5) L).ncard := by
  rw [exact_step n L (by omega),Nat.mul_comm 15]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (choices_lower (n+2) L (by omega) (by omega))) _

def witnesses : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 16
  | 4 => 130
  | n+5 => witnesses (n+4) + witnesses (n+3) + 15 * witnesses (n+2)

theorem witness_lower (m : ℕ) (large : 2≤m) (L : ℕ) (room : m+5≤L) :
    witnesses m ≤ (visible m L).ncard := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 | 1 => omega
    | 2 => exact initial_two.trans (visible_mono 2 room)
    | 3 => exact initial_three.trans (visible_mono 3 room)
    | 4 => exact initial_four.trans (visible_mono 4 room)
    | n+5 =>
      rw [witnesses]
      refine le_trans ?_ (visible_step n L room)
      exact Nat.add_le_add (Nat.add_le_add
        (ih (n+4) (by omega) (by omega) (by omega))
        (ih (n+3) (by omega) (by omega) (by omega)))
        (Nat.mul_le_mul_left _ (ih (n+2) (by omega) (by omega) (by omega)))

end WordBases.Pieces
