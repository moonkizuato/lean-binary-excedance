module
public import WordBases.FoldPeakWeights

/-! Strict comparisons for the first lengths. Shift by 17/20 before collecting coefficients. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

theorem Zone.start (h : Zone z) :
    2 < A z 3 ∧ 2*A z 2 < A z 4 ∧ A z 2 < A z 3 ∧
    2*z^2*z*(1+z) < A z 3 := by
  have hx : 0 < z-17/20 := sub_pos.mpr h.base
  generalize he : z - 17/20 = x at hx
  rw [show z=17/20+x by linarith]
  refine ⟨?_,?_,?_,?_⟩ <;> apply sub_pos.mp <;> simp only [A] <;> ring_nf <;> positivity

def Saving (z : ℝ) (n : ℕ) (X : ℝ) : Prop :=
  X ≤ z*A z n ∧ 2*z*X < A z (n+1)

theorem Saving.down (hz : 0 < z) (h : Saving z n B) (e : C ≤ B) : Saving z n C :=
  ⟨e.trans h.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by positivity)) h.2⟩

theorem Zone.save_two (h : Zone z) : Saving z 2 (z^2 * (1+z)) := by
  have hx : 0 < z-17/20 := sub_pos.mpr h.base
  generalize he : z - 17/20 = x at hx
  rw [show z=17/20+x by linarith]
  refine ⟨le_of_lt ?_,?_⟩ <;> apply sub_pos.mp <;> simp only [A] <;> ring_nf <;> positivity

theorem Zone.save_three (h : Zone z) :
    Saving z 3 (A z 2) ∧ Saving z 3 (z^2*(1+z+z^2)) ∧
    Saving z 3 (z^2*(A z 2+z^2)) ∧ Saving z 3 (2*z^2*z*(1+z^2)) ∧
    Saving z 3 (z^2*(2*z^2+1)) := by
  have weak : 2*z^2*z*(1+z^2) ≤ z*A z 3 := by
    have hz := h.pos
    have q := mul_nonneg (pow_nonneg hz.le 3) h.poly
    unfold P at q
    simp only [A]
    linarith
  refine ⟨⟨le_of_lt ?_,?_⟩,⟨le_of_lt ?_,?_⟩,⟨le_of_lt ?_,?_⟩,⟨weak,?_⟩,⟨le_of_lt ?_,?_⟩⟩
  all_goals
    have hx : 0 < z-17/20 := sub_pos.mpr h.base
    generalize he : z - 17/20 = x at hx
    rw [show z=17/20+x by linarith]
    apply sub_pos.mp
    simp only [A]
    ring_nf
    positivity

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
