module
public import WordBases.FoldEndsExpansion

/-! Two exact cutoff calculations use only comparisons of small integer polynomials. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem clearing (hb : 0 < b) (hn : 3 ≤ n) (a : ℕ) :
    (splitValue (a/(b:ℝ)) n < side (a/(b:ℝ)) n ↔ splitNumerator a b n < sideNumerator a b n) ∧
    (side (a/(b:ℝ)) n < splitValue (a/(b:ℝ)) n ↔ sideNumerator a b n < splitNumerator a b n) := by
  have e := clear_gap hb hn a
  have p : (0:ℝ)<(b:ℝ)^4 := by positivity
  constructor
  · rw [← sub_neg,← mul_lt_mul_iff_right₀ p,mul_zero,e,sub_neg,Nat.cast_lt]
  rw [← sub_pos,← mul_pos_iff_of_pos_left p,e,sub_pos,Nat.cast_lt]

theorem cutoff_of_adjacent (hz : 0 < z) (low : z ≤ 1/512) (hn : 3 ≤ n)
    (a : splitValue z n ≤ side z n) (b : side z (n+1) < splitValue z (n+1)) : cutoff z=n := by
  have e := (last_length hz low (by omega : 2 ≤ n)).mp ((optimal_iff hz low hn).mpr a)
  have h := candidate_beats hz (by omega : 3 ≤ n+1) b
  have g : ¬(n+1 ≤ cutoff z) := fun f => h.ne ((last_length hz low (by omega)).mpr f)
  omega

theorem limit_signs :
    splitValue (1/512) 1429154 < side (1/512) 1429154 ∧
      side (1/512) 1429155 < splitValue (1/512) 1429155 := by
  have f := (clearing (by decide : 0 < 512) (by decide : 3 ≤ 1429154) 1).1
  have h := (clearing (by decide : 0 < 512) (by decide : 3 ≤ 1429155) 1).2
  norm_num [splitNumerator,sideNumerator,lower,higher] at f h
  exact ⟨f,h⟩

theorem limit_cutoff : cutoff (1/512) = 1429154 :=
  cutoff_of_adjacent (by norm_num) le_rfl (by decide) limit_signs.1.le limit_signs.2

theorem thousand_signs :
    splitValue (1/1000) 5457795 < side (1/1000) 5457795 ∧
      side (1/1000) 5457796 < splitValue (1/1000) 5457796 := by
  have f := (clearing (by decide : 0 < 1000) (by decide : 3 ≤ 5457795) 1).1
  have h := (clearing (by decide : 0 < 1000) (by decide : 3 ≤ 5457796) 1).2
  norm_num [splitNumerator,sideNumerator,lower,higher] at f h
  exact ⟨f,h⟩

theorem thousand_cutoff : cutoff (1/1000) = 5457795 :=
  cutoff_of_adjacent (by norm_num) (by norm_num) (by decide) thousand_signs.1.le thousand_signs.2


theorem thousand_winners :
    (∀ v : List ℕ, v.length=5457795 →
      (mass (1/1000:ℝ) v=peak (1/1000) 5457795 ↔ v=ends 5457795)) ∧
    (∀ v : List ℕ, v.length=5457796 →
      (mass (1/1000:ℝ) v=peak (1/1000) 5457796 ↔
       v=challenger 2728897 2728898 ∨ v=challenger 2728898 2728897)) := by
  have p : (0:ℝ) < 1/1000 := by norm_num
  have l : (1:ℝ)/1000 ≤ 1/512 := by norm_num
  have h : Window (1/1000) 5457796 := by norm_num [Window]
  refine ⟨(unique_iff p l (by decide)).mpr thousand_signs.1,fun v g => ?_⟩
  rw [(window_maximum p l h (by decide)).2 v g,Winners]
  have f := thousand_signs.2
  exact ⟨fun r => r.elim (fun e => (f.not_ge e.2).elim) And.left,fun e => Or.inr ⟨e,f.le⟩⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
