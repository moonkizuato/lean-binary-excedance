module
public import WordBases.FoldEndsMany

/-! The first finite-length transition. The full peak and all equality cases inside the window. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

open Moment

theorem global_upper (hz : 0 < z) (low : z ≤ 1/512) (h : Window z n)
    (hn : 3 ≤ n) (g : v.length=n) (win : z^2*best z n ≤ mass z v) : Winners z n v := by
  rcases le_or_gt (occupied v) 3 with f|f
  · exact first_three hz (by linarith) h hn g f win
  have q := many hz low h g f
  have p : z^2*side z n ≤ z^2*best z n := mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg z)
  exact (q.not_ge (p.trans win)).elim

theorem best_le (hz : 0 < z) (hn : 3 ≤ n) : z^2*best z n ≤ peak z n := by
  obtain ⟨v,g,_,p⟩ := exists_best z hn
  rw [← p.mass hn]
  exact (peak_spec hz n).2.1 v g

theorem window_maximum (hz : 0 < z) (low : z ≤ 1/512) (h : Window z n) (hn : 3 ≤ n) :
    peak z n = z^2*best z n ∧
      ∀ v : List ℕ, v.length=n → (mass z v=peak z n ↔ Winners z n v) := by
  obtain ⟨w,g,e⟩ := (peak_spec hz n).2.2
  have p := global_upper hz low h hn g ((best_le hz hn).trans e.ge)
  have l := e.symm.trans (p.mass hn)
  refine ⟨l,fun v f => ?_⟩
  rw [l]
  exact ⟨fun r => global_upper hz low h hn f r.ge,fun q => q.mass hn⟩

theorem candidate_beats (hz : 0 < z) (hn : 3 ≤ n) (q : side z n < splitValue z n) :
    mass z (ends n) < peak z n := by
  rw [ends_mass z (by omega)]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (q.trans_le (le_max_right ..)) (pow_pos hz 2))
    (best_le hz hn)

theorem winner_three (hz : 0 < z) (low : z ≤ 1/512) (h : Window z n)
    (hn : 3 ≤ n) (p : side z n ≤ splitValue z n) :
    mass z (challenger (lower n) (higher n)) = peak z n ∧
      mass z (challenger (higher n) (lower n)) = peak z n := by
  obtain ⟨l,r,g,_⟩ := halves hn
  have f := (window_maximum hz low h hn).2
  exact ⟨(f _ ((challenger_length l r).trans g)).mpr (Or.inr ⟨Or.inl rfl,p⟩),
    (f _ ((challenger_length r l).trans (by omega))).mpr (Or.inr ⟨Or.inr rfl,p⟩)⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
