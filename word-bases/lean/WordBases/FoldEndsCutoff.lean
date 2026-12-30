module
public import WordBases.FoldEndsScale

/-! The last optimal length and the only possible tie in length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def cutoff (z : ℝ) :=
  let k := index z
  if splitValue z (2*k+2) ≤ side z (2*k+2) then 2*k+2 else 2*k+1

theorem cutoff_range (z : ℝ) : 2*index z+1 ≤ cutoff z ∧ cutoff z ≤ 2*index z+2 := by
  unfold cutoff
  dsimp
  split <;> omega

theorem cutoff_adjacent (hz : 0 < z) (low : z ≤ 1/512) :
    3 ≤ cutoff z ∧ mass z (ends (cutoff z)) = peak z (cutoff z) ∧
      mass z (ends (cutoff z+1)) < peak z (cutoff z+1) := by
  let k := index z
  have p : 0 < k := index_pos hz low
  have g := (odd_test hz low p).mpr (le_refl k)
  have q : ¬ mass z (ends (2*(k+1)+1))=peak z (2*(k+1)+1) := by
    rw [odd_test hz low (by omega)]
    exact Nat.not_succ_le_self k
  have e : mass z (ends (2*k+2+1)) < peak z (2*k+2+1) := by
    rw [show 2*k+2+1=2*(k+1)+1 by omega]
    exact lt_of_le_of_ne ((peak_spec hz _).2.1 _ (ends_length (by omega))) q
  change 3 ≤ (if splitValue z (2*k+2) ≤ side z (2*k+2) then 2*k+2 else 2*k+1) ∧ _
  dsimp [cutoff,k] at *
  split
  · rename_i h
    exact ⟨by omega,(optimal_iff hz low (by omega)).mpr h,e⟩
  rename_i h
  exact ⟨by omega,g,(lost_iff hz low (by omega)).mpr (lt_of_not_ge h)⟩

theorem earlier (hz : 0 < z) (low : z ≤ 1/512) (hn : 3 ≤ n) (g : n < cutoff z) :
    ∀ v : List ℕ, v.length=n → (mass z v=peak z n ↔ v=ends n) :=
  before hz low hn g (cutoff_adjacent hz low).2.1

theorem later (hz : 0 < z) (low : z ≤ 1/512) (g : cutoff z < n) :
    mass z (ends n) < peak z n := by
  obtain ⟨p,_,q⟩ := cutoff_adjacent hz low
  rcases eq_or_lt_of_le (show cutoff z+1 ≤ n by omega) with rfl|f
  · exact q
  exact candidate_beats hz (by omega)
    (afterwards hz (by omega) ((lost_iff hz low (by omega)).mp q).le f)

theorem last_length (hz : 0 < z) (low : z ≤ 1/512) (hn : 2 ≤ n) :
    mass z (ends n)=peak z n ↔ n ≤ cutoff z := by
  obtain ⟨p,q,_⟩ := cutoff_adjacent hz low
  refine ⟨fun h => le_of_not_gt (fun g => (later hz low g).ne h),fun h => ?_⟩
  rcases eq_or_lt_of_le hn with rfl|e
  · exact ((two hz).2 _ (ends_length le_rfl)).mpr rfl
  rcases eq_or_lt_of_le h with rfl|g
  · exact q
  exact (earlier hz low e g _ (ends_length hn)).mpr rfl

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
