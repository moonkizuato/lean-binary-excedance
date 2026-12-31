module
public import WordBases.FoldFrequencyTest

/-! Explicit discrepancy bounds for the descending and ascending parts of a full cell. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem half_lengths (p : 20001 ≤ k) :
    22*(k+1) ≤ 16*(turn (k+1)-cap k)+85 ∧
    16*(turn (k+1)-cap k) ≤ 22*(k+1)+1 ∧
    22*(k+1) ≤ 11*(cap (k+1)-turn (k+1))+85 ∧
    11*(cap (k+1)-turn (k+1)) ≤ 22*(k+1)+1 := by
  have := cap_bounds p
  have := cap_bounds (show 20001 ≤ k+1 by omega)
  have := turn_eq (show 20002 ≤ k+1 by omega)
  have := remainders (k+1)
  have e : (k+1)^2=k^2+2*k+1 := by ring
  omega

theorem fall_ranks (p : 20002 ≤ k) (l : 0 ≤ x) (r : x ≤ 1)
    (a : cap k < n) (b : n ≤ turn (k+1)) :
    (below x n → ((turn (k+1)+1-n:ℕ):ℝ) ≤ x*((turn (k+1)-cap k:ℕ):ℝ)+30) ∧
    (¬below x n → ((n-cap k:ℕ):ℝ) ≤ (1-x)*((turn (k+1)-cap k:ℕ):ℝ)+30) := by
  have t : 20001 ≤ k := by omega
  have h := (cap_long p).trans a.le
  have z := cell_points t
  have e := (cell_iff h t).mpr ⟨a,by omega⟩
  have := falling h e b
  have := limits t
  obtain ⟨u,v,_⟩ := half_lengths t
  have y := rank_test (j := turn (k+1)+1-n) (B := 30) h
    (congrArg (·+1) e) l r (by decide : 11 ≤ 16) (by decide) (by omega)
    (by omega) u v (by omega)
  rw [show turn (k+1)-cap k+1-(turn (k+1)+1-n)=n-cap k by omega] at y
  exact y

theorem rise_ranks (p : 20002 ≤ k) (l : 0 ≤ x) (r : x ≤ 1)
    (a : turn (k+1) < n) (b : n ≤ cap (k+1)) :
    (below x n → ((n-turn (k+1):ℕ):ℝ) ≤ x*((cap (k+1)-turn (k+1):ℕ):ℝ)+42) ∧
    (¬below x n → ((cap (k+1)+1-n:ℕ):ℝ) ≤ (1-x)*((cap (k+1)-turn (k+1):ℕ):ℝ)+42) := by
  have t : 20001 ≤ k := by omega
  have z := cell_points t
  have h := (cap_long p).trans (show cap k ≤ n by omega)
  have e := (cell_iff h t).mpr ⟨by omega,b⟩
  have := (rising h e a.le).2
  have := limits t
  obtain ⟨_,_,u,v⟩ := half_lengths t
  have y := rank_test (j := n-turn (k+1)) (B := 42) h
    (congrArg (·+1) e) l r (by decide : 11 ≤ 11) (by decide) (by omega)
    (by omega) u v (by omega)
  rw [show cap (k+1)-turn (k+1)+1-(n-turn (k+1))=cap (k+1)+1-n by omega] at y
  exact y

theorem fall_error (p : 20002 ≤ k) (l : 0 ≤ x) (r : x ≤ 1) :
    error (below x) x (cap k) (turn (k+1)) ≤ 30 := by
  have g := sub_nonneg.mpr r
  apply combine
  · apply backward (by positivity)
    exact fun _ a b => (fall_ranks p l r a b).1
  apply forward (by positivity)
  exact fun _ a b => (fall_ranks p l r a b).2

theorem rise_error (p : 20002 ≤ k) (l : 0 ≤ x) (r : x ≤ 1) :
    error (below x) x (turn (k+1)) (cap (k+1)) ≤ 42 := by
  have g := sub_nonneg.mpr r
  apply combine
  · apply forward (by positivity)
    exact fun _ a b => (rise_ranks p l r a b).1
  apply backward (by positivity)
  exact fun _ a b => (rise_ranks p l r a b).2

theorem cell_error (p : 20002 ≤ k) (l : 0 ≤ x) (r : x ≤ 1) :
    error (below x) x (cap k) (cap (k+1)) ≤ 72 := by
  obtain ⟨a,b,c,_⟩ := cell_points (show 20001 ≤ k by omega)
  exact (split_error _ _ a.le (b.le.trans c)).trans
    ((add_le_add (fall_error p l r) (rise_error p l r)).trans (by norm_num))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
