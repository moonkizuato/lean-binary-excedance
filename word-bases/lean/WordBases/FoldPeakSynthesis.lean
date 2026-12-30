module
public import WordBases.FoldPeakComparison

/-! The interval in which the all-twos vector has bounded relative loss yet fails the finite maximum test. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem between (hz : 0 < z) :
    ((∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        peak z n ≤ M*Spacing.mass z (List.replicate n 2)) ∧
      (∃ n : ℕ, Spacing.mass z (List.replicate n 2) < peak z n)) ↔
      threshold 1 ≤ z ∧ z < critical := by
  simp only [value,bounded_loss hz]
  refine and_congr_right (fun _ => ⟨?_,fun e => ?_⟩)
  · rintro ⟨n,g⟩
    exact lt_of_not_ge (fun p => g.ne (peak_value p n).symm)
  exact ⟨3,by rw [three_peak hz e];exact (obstruction hz).mpr e⟩

theorem four_fifths :
    (∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, peak (4/5) n ≤ M*Spacing.mass (4/5 : ℝ) (List.replicate n 2)) ∧
    (∀ v : List ℕ, v.length=3 → (Spacing.mass (4/5 : ℝ) v = peak (4/5) 3 ↔ v=[3,0,3])) ∧
    5^6 * peak (4/5) 3 = 32800 ∧
    5^6 * Spacing.mass (4/5 : ℝ) [2,2,2] = 29696 := by
  have p : (0:ℝ)<4/5 := by norm_num
  have a : threshold 1 ≤ 4/5 := by linarith [first_switch.2]
  have b : (4:ℝ)/5 < critical := by linarith [critical_bracket.1]
  refine ⟨((between p).mpr ⟨a,b⟩).1,fun _ e => three_unique p b e,?_,?_⟩
  · rw [three_peak p b,competitor]
    norm_num
  rw [show [2,2,2]=List.replicate 3 (2:ℕ) by rfl,value]
  norm_num [A]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
