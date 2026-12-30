module
public import WordBases.FoldDiluteNeighbors

/-! Local comparisons determine the maxima of the full family, including ties. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

theorem junction_pos (hr : 0 < r) : 0 < junction r := by
  rcases eq_or_lt_of_le (show 1 ≤ r by omega) with e|e
  · subst r
    linarith only [small_junction.1]
  exact lt_trans (by linarith only [small_junction.1] : 0 < junction 1)
    (junction_mono (by decide) e)

theorem decline (hx : 0 < x) (hr : 0 < r) (h : x < junction r) (e : r < k) :
    branch x k < branch x r := by
  induction k, e using Nat.le_induction with
  | base => exact better_left hx hr h
  | succ k p ih =>
    exact lt_trans (better_left hx (by omega) (h.trans (junction_mono hr p))) ih

theorem climb (hx : 0 < x) (hk : 0 < k) (h : junction r < x) (e : k ≤ r) :
    branch x k < branch x (r+1) := by
  induction r, e using Nat.le_induction with
  | base => exact better_right hx hk h
  | succ r p ih =>
    exact (ih ((junction_mono (by omega : 0 < r) (by omega : r < r+1)).trans h)).trans
      (better_right hx (by omega) h)

theorem outside_right (hx : 0 < x) (hr : 0 < r) (h : x ≤ junction r) (e : r < k) :
    branch x k ≤ branch x r ∧ (branch x k=branch x r → k=r+1) := by
  rcases lt_or_eq_of_le h with u|u
  · have l := decline hx hr u e
    exact ⟨l.le,fun eq => (l.ne eq).elim⟩
  have a := (neighboring_tie hx hr).mpr u
  rcases eq_or_lt_of_le (show r+1 ≤ k by omega) with g|g
  · subst k
    exact ⟨a.le,fun _ => rfl⟩
  have l := (decline hx (by omega : 0 < r+1)
    (u.trans_lt (junction_mono hr (by omega))) g).trans_eq a
  exact ⟨l.le,fun eq => (l.ne eq).elim⟩

theorem outside_left (hx : 0 < x) (hk : 0 < k) (h : junction r ≤ x) (e : k ≤ r) :
    branch x k ≤ branch x (r+1) ∧ (branch x k=branch x (r+1) → k=r) := by
  rcases lt_or_eq_of_le h with u|u
  · have l := climb hx hk u e
    exact ⟨l.le,fun eq => (l.ne eq).elim⟩
  have a := (neighboring_tie hx (by omega : 0 < r)).mpr u.symm
  rcases eq_or_lt_of_le e with g|g
  · subst k
    exact ⟨a.ge,fun _ => rfl⟩
  have l : branch x k < branch x r := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact climb hx hk ((junction_mono (by omega) (by omega : j < j+1)).trans_eq u) (by omega)
  exact ⟨l.le.trans a.ge,fun eq => (l.ne (eq.trans a)).elim⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
