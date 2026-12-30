module
public import WordBases.FoldPeakMiddle

/-! Complete the induction basis through three sites. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem three_two (h : Zone z) (x y : ℕ) (hab : a ≤ b) (hb : b ≤ i)
    (e : w=(i-a)+(i-b)+2) : Here z i a b [w,x,y] := by
  by_cases p : x=0 ∨ 4≤x
  · apply below_three h
    rw [split_two z _ (hab.trans hb) hb e]
    have f := (pair h x y).out_le h (hab.trans hb) (show 2 ≤ 2+(i-a) by omega) (by omega)
    have g := (pair h x y).out_le h hb (show 2 ≤ 2+(i-b) by omega) (by omega)
    simp [cap,D] at f g
    simp only [A]
    linarith [mul_le_mul_of_nonneg_left (tail_small h (i+1) y p) (sq_nonneg z)]
  by_cases q : x=3
  · subst x
    exact three_off h _ hab hb e
  exact three_center h _ hab hb e (by omega) (by omega)

theorem triple (h : Zone z) (w x y : ℕ) : Bound z [w,x,y] := by
  apply extend h (pair h _ _)
  intro i a b hab hb
  by_cases p : w=0
  · subst w
    apply below_three h
    rw [flow_zero]
    exact (pair h x y).ready.le (by omega) (by omega)
  by_cases q : w ≤ (i-a)+(i-b)+1
  · exact three_thin h _ _ hab hb (by omega) q
  by_cases u : w=(i-a)+(i-b)+2
  · exact three_two h _ _ hab hb u
  by_cases r : w=(i-a)+(i-b)+3
  · exact three_three h _ _ hab hb r
  by_cases s : w=(i-a)+(i-b)+4
  · exact three_four h _ _ hab hb s
  exact three_long (d:=w-((i-a)+(i-b))) h _ _ hab hb (by omega) (by omega)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
