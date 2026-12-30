module
public import WordBases.FoldEndsAfter

/-! An all-length decision by a single scalar comparison, including the equality case. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

open Moment

theorem optimal_iff (hz : 0 < z) (low : z ≤ 1/512) (hn : 3 ≤ n) :
    mass z (ends n) = peak z n ↔ splitValue z n ≤ side z n := by
  refine ⟨fun e => le_of_not_gt (fun h => (candidate_beats hz hn h).ne e),fun h => ?_⟩
  have g := inside_window hz (by linarith) hn h
  rw [(window_maximum hz low g hn).1,best,max_eq_left h]
  exact ends_mass z (by omega)

theorem unique_iff (hz : 0 < z) (low : z ≤ 1/512) (hn : 3 ≤ n) :
    (∀ v : List ℕ, v.length=n → (mass z v=peak z n ↔ v=ends n)) ↔
      splitValue z n < side z n := by
  constructor
  · intro f
    have a := (optimal_iff hz low hn).mp ((f _ (ends_length (by omega))).mpr rfl)
    have g := inside_window hz (by linarith) hn a
    by_contra! c
    obtain ⟨l,r,e,_⟩ := halves hn
    have w := (winner_three hz low g hn c).1
    have k := (f _ ((challenger_length l r).trans e)).mp w
    have zc := challenger_count l r
    rw [k,ends_count (by omega)] at zc
    omega
  intro q v hv
  have g := inside_window hz (by linarith) hn q.le
  rw [(window_maximum hz low g hn).2 v hv]
  exact ⟨fun h => h.elim And.left (fun e => (q.not_ge e.2).elim),
    fun h => Or.inl ⟨h,q.le⟩⟩

theorem lost_iff (hz : 0 < z) (low : z ≤ 1/512) (hn : 3 ≤ n) :
    mass z (ends n) < peak z n ↔ side z n < splitValue z n := by
  refine ⟨fun e => lt_of_not_ge (fun p => e.ne ((optimal_iff hz low hn).mpr p)),
    candidate_beats hz hn⟩

theorem no_return (hz : 0 < z) (low : z ≤ 1/512) (hn : 3 ≤ n)
    (h : ¬(∀ v : List ℕ, v.length=n → (mass z v=peak z n ↔ v=ends n))) :
    ∀ k : ℕ, n < k → mass z (ends k) < peak z k := by
  rw [unique_iff hz low hn] at h
  exact fun k e => candidate_beats hz (by omega) (afterwards hz hn (le_of_not_gt h) e)

theorem before (hz : 0 < z) (low : z ≤ 1/512) (hn : 3 ≤ n)
    (e : n < k) (h : mass z (ends k) = peak z k) :
    ∀ v : List ℕ, v.length=n → (mass z v=peak z n ↔ v=ends n) := by
  by_contra c
  exact (no_return hz low hn c k e).ne h

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
