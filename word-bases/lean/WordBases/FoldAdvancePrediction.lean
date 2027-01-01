module
public import WordBases.FoldAdvanceReadout

/-! The two middle mesh queries have the lower rank as their unique limiting prediction and the upper rank as their unique winning rank. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def Predicted (n j r : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≠ r →
    branch (scaled n (mesh n j)) k < branch (scaled n (mesh n j)) r

theorem forecast_lower (hr : 2 ≤ r) (e : size r ≤ n) (f : Separated n r)
    (l : tick n r-2 ≤ j) (u : j ≤ tick n r) : Predicted n j r := by
  have h : 0 < r := by omega
  obtain ⟨p,t⟩ := four_local hr e f l (by omega)
  have v := (mesh_mono (size_two e) u).trans_lt (mesh_switch hr e f).2.2.1
  have y := (scaled_mono (size_two e) p.1 v).trans_eq
    (sample_spec (junction_pos h) (size_two e)).2
  have x : 0 < scaled n (mesh n j) := by linarith only [(abs_lt.mp t).1,junction_min h]
  intro k hk a
  rcases lt_or_gt_of_ne a with b|b
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    exact climb x hk (by linarith only [junction_gap (by omega : 0 < m),(abs_lt.mp t).1])
      (by omega)
  exact decline x h y b

theorem forecast_upper (hr : 2 ≤ r) (e : size r ≤ n) (f : Separated n r) :
    Predicted n (tick n r+1) (r+1) := by
  have h : 0 < r := by omega
  have d := size_two e
  obtain ⟨p,t⟩ := four_local hr e f (by omega) (le_refl _)
  have x := sample_spec (junction_pos h) d
  have z := x.2.symm.trans_lt (scaled_mono d x.1 (mesh_switch hr e f).2.2.2)
  have a := (junction_pos h).trans z
  intro k hk q
  rcases lt_or_gt_of_ne q with b|b
  · exact climb a hk z (by omega)
  exact decline a (by omega) (by linarith only [(abs_lt.mp t).2,junction_gap h]) b

theorem two_disagreements (hr : 2 ≤ r) (e : size r ≤ n) (f : Separated n r)
    (l : tick n r-2 ≤ j) (u : j ≤ tick n r+1) :
    (Predicted n j r ∧ Only n (mesh n j) (r+1)) ↔ j=tick n r-1 ∨ j=tick n r := by
  obtain ⟨a,b,c,_⟩ := readout hr e f
  have v := tick_large hr e
  constructor
  · rintro ⟨p,t⟩
    have g := (four_local hr e f l u).1.1
    by_contra! bad
    rcases (by omega : j=tick n r-2 ∨ j=tick n r+1) with rfl|rfl
    · have h := a.unique (t.wins g)
      omega
    exact (p (r+1) (by omega) (by omega)).not_ge
      (forecast_upper hr e f r (by omega) (by omega)).le
  intro q
  refine ⟨forecast_lower hr e f l (by omega),?_⟩
  rcases q with rfl|rfl
  · exact b
  exact c

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
