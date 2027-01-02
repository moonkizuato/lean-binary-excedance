module
public import WordBases.FoldMixtureForecast

/-! A common outer and inner interval for a range of corrections. Lipschitz continuity charges only the total length of the two discarded ends. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def left (a : ℝ) := 27*a-27/2
def right (a : ℝ) := left a+27

theorem left_mono (u : a ≤ b) : left a ≤ left b := by
  unfold left
  linarith only [u]

theorem right_mono (u : a ≤ b) : right a ≤ right b :=
  add_le_add (left_mono u) le_rfl

theorem outer_mass (l : a ≤ z) (r : z ≤ b) :
    law (right b) - law (left a) ≤ success z + 27/62*(b-a) := by
  have p := law_dist (left_mono l)
  have q := law_dist (right_mono r)
  change law (right b)-law (left a) ≤ law (right z)-law (left z)+_
  unfold right left at *
  linarith only [p,q]

theorem inner_mass (l : a ≤ z) (r : z ≤ b) :
    success z - 27/62*(b-a) ≤ law (right a) - law (left b) := by
  have p := law_dist (left_mono r)
  have q := law_dist (right_mono l)
  change law (right z)-law (left z)-_ ≤ _
  unfold right left at *
  linarith only [p,q]

theorem outer_sum (h : i ≤ j) (g : ∀ n : ℕ, i ≤ n → n ≤ j → a ≤ dft n ∧ dft n ≤ b) :
    ((j:ℝ)-i)*(law (right b)-law (left a)) ≤
      expected dft i j+((j:ℝ)-i)*(27/62*(b-a)) := by
  rw [← constant_sum _ h,← constant_sum _ h,expected,← sum_add_distrib]
  apply sum_le_sum
  intro n t
  obtain ⟨u,v⟩ := mem_Ioc.mp t
  exact outer_mass (g n u.le v).1 (g n u.le v).2

theorem inner_sum (h : i ≤ j) (g : ∀ n : ℕ, i ≤ n → n ≤ j → a ≤ dft n ∧ dft n ≤ b) :
    expected dft i j-((j:ℝ)-i)*(27/62*(b-a)) ≤
      ((j:ℝ)-i)*(law (right a)-law (left b)) := by
  rw [← constant_sum _ h,← constant_sum _ h,expected,← sum_sub_distrib]
  apply sum_le_sum
  intro n t
  obtain ⟨u,v⟩ := mem_Ioc.mp t
  exact inner_mass (g n u.le v).1 (g n u.le v).2

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
