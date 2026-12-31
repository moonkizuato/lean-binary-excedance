module
public import WordBases.FoldFrequencyProfile

/-! The minimum immediately precedes the first hit and the maximum is exactly the last hit. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem extremal_points (p : 20001 ≤ k) :
    startN ≤ turn (k+1) ∧ nominalWidth (turn (k+1))=k ∧
    startN ≤ last (k+1) ∧ nominalWidth (last (k+1))=k := by
  obtain ⟨a,b,c,_,h⟩ := cell_points p
  have g := h.trans b.le
  exact ⟨h,(cell_iff h p).mpr ⟨a,b.le.trans c⟩,g,(cell_iff g p).mpr ⟨a.trans b,c⟩⟩

theorem attained (p : 20001 ≤ k) :
    delta (turn (k+1))=dip k ∧ delta (last (k+1))=peak k := by
  obtain ⟨a,b,c,d⟩ := extremal_points p
  have := falling a b le_rfl
  have := overshoot c d le_rfl
  omega

theorem min_unique (h : startN ≤ n) (e : nominalWidth n=k) :
    dip k ≤ delta n ∧ (delta n=dip k ↔ n=turn (k+1)) := by
  rcases le_total n (turn (k+1)) with a|a
  · have := falling h e a
    omega
  have := (rising h e a).2.1
  have t : 20001 ≤ k := by rw [← e];exact width_min h
  exact ⟨by omega,fun _ => by omega,fun p => p ▸ (attained t).1⟩

theorem max_unique (h : startN ≤ n) (e : nominalWidth n=k) :
    delta n ≤ peak k ∧ (delta n=peak k ↔ n=last (k+1)) := by
  have t : 20001 ≤ k := by rw [← e];exact width_min h
  rcases lt_or_ge n (last (k+1)) with a|a
  · rcases peak_gap h e a.le with r|r
    · omega
    have := falling h e r.le
    have := falling_bound t ((cell_iff h t).mp e).1
    omega
  have := overshoot h e a
  omega

theorem extrema (p : 20001 ≤ k) :
    (∃! n, startN ≤ n ∧ nominalWidth n=k ∧ delta n=dip k) ∧
    (∃! n, startN ≤ n ∧ nominalWidth n=k ∧ delta n=peak k) := by
  obtain ⟨a,b,c,d⟩ := extremal_points p
  exact ⟨⟨_,⟨a,b,(attained p).1⟩,fun _ q => (min_unique q.1 q.2.1).2.mp q.2.2⟩,
    ⟨_,⟨c,d,(attained p).2⟩,fun _ q => (max_unique q.1 q.2.1).2.mp q.2.2⟩⟩

theorem envelope (h : startN ≤ n) :
    35*(nominalWidth n+1) ≤ delta n+74 ∧
    delta n ≤ 57*(nominalWidth n+1)+244 := by
  have := limits (width_min h)
  have := (min_unique h rfl).1
  have := (max_unique h rfl).1
  omega

theorem scale_bounds (h : startN ≤ n) (e : nominalWidth n+1=d) :
    27*d^2+101 < 16*n+111*d ∧ 16*n+57*d ≤ 27*d^2+17 := by
  obtain ⟨a,b⟩ := (width_spec h d).mp e
  have s : 20002 ≤ d := by have := width_min h; omega
  have l : d-1+1=d := by omega
  have m := congrArg (fun x => x^2) l
  exact ⟨by nlinarith only [a,l,m],by omega⟩

theorem size_of_cell (p : 20001 ≤ k) :
    54*(k+1) ≤ 16*(cap (k+1)-cap k)+99 ∧
    16*(cap (k+1)-cap k)+69 ≤ 54*(k+1) := by
  have a := cap_bounds p
  have b := cap_bounds (show 20001 ≤ k+1 by omega)
  have e : (k+1)^2=k^2+2*k+1 := by ring
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
