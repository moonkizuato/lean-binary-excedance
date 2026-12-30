module
public import WordBases.FoldEndsCrossing

/-! At each sufficiently large fixed length there is a single transition for all positive real weights. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def crossing (n : ℕ) : ℝ :=
  if h : 1429155 ≤ n then (fixed_tie h).choose else 0

theorem crossing_spec (h : 1429155 ≤ n) :
    0 < crossing n ∧ crossing n < 1/512 ∧ splitValue (crossing n) n=side (crossing n) n := by
  rw [crossing,dite_eq_left h]
  exact (fixed_tie h).choose_spec

theorem crossing_unique (h : 1429155 ≤ n) (hz : 0 < z) :
    splitValue z n=side z n ↔ z=crossing n := by
  obtain ⟨p,_,r⟩ := crossing_spec h
  refine ⟨fun e => ?_,fun e => by rw [e,r]⟩
  rcases lt_trichotomy z (crossing n) with t|t|t
  · exact ((higher_weight hz t (by omega) e.ge).ne r.symm).elim
  · exact t
  exact ((higher_weight p t (by omega) r.ge).ne e.symm).elim

theorem decreasing (h : 1429155 ≤ n) (e : n < k) : crossing k < crossing n := by
  obtain ⟨p,_,r⟩ := crossing_spec h
  obtain ⟨q,_,f⟩ := crossing_spec (show 1429155 ≤ k by omega)
  have t := afterwards p (by omega) r.ge e
  by_contra! a
  rcases eq_or_lt_of_le a with g|g
  · rw [g] at t
    exact t.ne f.symm
  exact (higher_weight p g (by omega) t.le).ne f.symm

theorem fixed_length (h : 1429155 ≤ n) (hz : 0 < z) :
    (mass z (ends n) = peak z n ↔ z ≤ crossing n) ∧
    ((∀ v : List ℕ, v.length=n → (mass z v=peak z n ↔ v=ends n)) ↔ z < crossing n) ∧
    (mass z (ends n) < peak z n ↔ crossing n < z) := by
  obtain ⟨p,q,f⟩ := crossing_spec h
  have g : 3 ≤ n := by omega
  have miss (e : crossing n < z) := candidate_beats hz g (higher_weight p e g f.ge)
  have opt : mass z (ends n)=peak z n ↔ z ≤ crossing n := by
    refine ⟨fun k => le_of_not_gt (fun e => (miss e).ne k),fun e => ?_⟩
    rw [optimal_iff hz (e.trans q.le) g]
    rcases eq_or_lt_of_le e with rfl|t
    · exact f.le
    exact (lower_weight hz t g f.le).le
  refine ⟨opt,⟨fun k => ?_,fun e => ?_⟩,⟨fun r => lt_of_not_ge (fun e => r.ne (opt.mpr e)),miss⟩⟩
  · have r := opt.mp ((k _ (ends_length (by omega))).mpr rfl)
    refine lt_of_le_of_ne r (fun w => ?_)
    subst z
    exact ((unique_iff p q.le g).mp k).ne f
  exact (unique_iff hz (e.le.trans q.le) g).mpr (lower_weight hz e g f.le)

theorem at_crossing (h : 1429155 ≤ n) :
    peak (crossing n) n=(crossing n)^2*side (crossing n) n ∧
    ∀ v : List ℕ, v.length=n →
      (mass (crossing n) v=peak (crossing n) n ↔
        v=ends n ∨ v=challenger (lower n) (higher n) ∨ v=challenger (higher n) (lower n)) := by
  obtain ⟨p,q,f⟩ := crossing_spec h
  have g : 3 ≤ n := by omega
  have t := inside_window p (by linarith) g f.le
  obtain ⟨a,b⟩ := window_maximum p q.le t g
  refine ⟨by rw [a,best,max_eq_left f.le],fun v e => ?_⟩
  rw [b v e,Winners,f]
  simp

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
