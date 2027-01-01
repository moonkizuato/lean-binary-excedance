module
public import WordBases.FoldAdvanceEntry

/-! An upper bound relative to the power envelope at the shifted argument. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def cap (z y : ℝ) (r : ℕ) :=
  max (term y r) (roof y/2)+(5*(r:ℝ)+3)*z^2*roof y

theorem mass_cap (p : Light n z) (h : 6 ≤ scaled n z)
    (f : ls.length=n) (c₀ : occupied ls=r+1) (hr : 3 ≤ r) :
    mass z ls ≤ z^2 * cap z (shifted n z) r := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨i,w,ys,hw,dy,rfl⟩ := extract c₀
  obtain ⟨l,b,ls,hb,dl,rfl⟩ := extract dy
  simp only [List.length_append,List.length_replicate,List.length_cons] at f
  rw [mass_flow,zeros,zero_add]
  refine (entry p h hw hb (by omega : i+1+l+1+ls.length=n) dl).trans_eq ?_
  unfold bound cap
  push_cast
  ring

theorem cap_winner (p : Light n z) (h : 6 ≤ scaled n z) (hn : 3 ≤ n)
    (w₀ : Wins n z r) (hr : 2 ≤ r) :
    peak z n/z^2 ≤ cap z (shifted n z) r := by
  rcases eq_or_lt_of_le hr with rfl|hr
  · have x : 0 ≤ shifted n z := by linarith only [h,scaled_le_shifted n p.pos]
    have g := roof_pos x
    exact (three_upper p.pos (by linarith only [p.low]) hn w₀).trans
      ((le_max_left ..).trans (le_add_of_nonneg_right (by positivity)))
  obtain ⟨ls,f,g,c₀⟩ := w₀
  rw [← g,div_le_iff₀' (pow_pos p.pos 2)]
  exact mass_cap p h f c₀ hr

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
