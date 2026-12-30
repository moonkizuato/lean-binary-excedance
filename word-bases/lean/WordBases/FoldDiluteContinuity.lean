module
public import WordBases.FoldDiluteSlopes

/-! Lipschitz control for the full envelope and a direct comparison with the peak at a nearby scaling variable. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

theorem branch_change (hB : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ B) (r : ℕ) :
    branch x r ≤ branch y r+ceiling B*|x-y| := by
  by_cases e : r=1
  · subst r
    rw [first,first]
    have p := le_mul_of_one_le_left (abs_nonneg (x-y)) (one_le_ceiling B)
    linarith only [p,le_abs_self (x-y)]
  rw [branch,branch,ite_eq_right e,ite_eq_right e]
  exact term_change hB hx hy h r

theorem envelope_change (hB : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ B) :
    envelope x ≤ envelope y+ceiling B*|x-y| := by
  obtain ⟨r,e⟩ := (envelope_spec hx).2
  rw [← e]
  exact (branch_change hB hx hy h r).trans (add_le_add_left ((envelope_spec hy).1 _) _)

theorem envelope_lipschitz (hB : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : x ≤ B) (b : y ≤ B) : |envelope x-envelope y| ≤ ceiling B*|x-y| := by
  have u := envelope_change hB hx hy a
  have v := envelope_change hB hy hx b
  rw [abs_sub_comm y] at v
  exact abs_le.mpr ⟨by linarith only [v],by linarith only [u]⟩

theorem scaled_le (h : Regime B n z) : scaled n z ≤ B :=
  (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)-1 ≤ n) (sq_nonneg z)).trans h.size

theorem comparison (h : Regime B n z) (hn : 2 ≤ n) (hx : 0 ≤ x) (a : x ≤ B) :
    |peak z n/z^2-envelope x| ≤ cost B*z+ceiling B*|scaled n z-x| := by
  have q := envelope_lipschitz h.bound (scaled_nonneg (by omega : 1 ≤ n) z)
    hx (scaled_le h) a
  obtain ⟨e,f⟩ := sandwich h hn
  have p := abs_sub_le (peak z n/z^2) (envelope (scaled n z)) (envelope x)
  rw [abs_of_nonneg e] at p
  exact p.trans (add_le_add f q)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
