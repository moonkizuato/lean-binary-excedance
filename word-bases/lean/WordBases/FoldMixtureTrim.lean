module
public import WordBases.FoldMixtureMoving

/-! Projection into a fixed interval does not change the hit conditions. Even the two boundary values force a miss. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def trim (t : ℝ) : ℝ := max (-3/2) (min (7/2) t)

theorem trim_left (a : t ≤ -3/2) : trim t= -3/2 := by
  exact max_eq_left ((min_le_right _ _).trans a)

theorem trim_right (a : 7/2 ≤ t) : trim t=7/2 := by
  rw [trim,min_eq_left a,max_eq_right (by norm_num : -(3:ℝ)/2 ≤ 7/2)]

theorem trim_range (t : ℝ) : -3/2 ≤ trim t ∧ trim t ≤ 7/2 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

theorem trim_mono : Monotone trim :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem trim_agree (h : 675000001 ≤ n)
    (p : |discrepancy n-27*t| ≤ 27/2 ∨ |discrepancy n-27*trim t| ≤ 27/2) :
    trim t=t := by
  obtain ⟨l,r⟩ := count_error h
  rcases le_total t (-3/2) with u|u
  · rw [trim_left u] at p
    rcases p with p|p <;> linarith only [(abs_le.mp p).2,l,u]
  rcases le_total (7/2) t with v|v
  · rw [trim_right v] at p
    rcases p with p|p <;> linarith only [(abs_le.mp p).1,r,v]
  rw [trim,min_eq_right v,max_eq_right u]

theorem trim_valid (q : Calibrated dft pred) :
    Calibrated (fun n => trim (dft n)) pred := by
  intro n h
  dsimp only
  constructor
  · intro a
    have p := (q n h).1 a
    rw [trim_agree h (.inl p)]
    exact p
  intro a
  rw [trim_agree h (.inr a.le)] at a
  exact (q n h).2 a

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
