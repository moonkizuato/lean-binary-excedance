module
public import WordBases.FoldAdvanceTick

/-! Away from two neighboring squares the translated switch and the forecast are strictly inside the same open unit interval. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem separation_test (hr : 2 ≤ r) (hn : 2 ≤ n) :
    Separated n r ↔
      (tick n r:ℝ)^2+buffer r < ((n:ℝ)-1)*junction r ∧
      ((n:ℝ)-1)*junction r+buffer r < ((tick n r:ℝ)+1)^2 := by
  obtain ⟨a,b⟩ := tick_band hr hn
  constructor
  · intro h
    have c := h (tick n r)
    have d := h (tick n r+1)
    rw [abs_of_nonneg (sub_nonneg.mpr a)] at c
    rw [Nat.cast_succ,abs_of_neg (sub_neg.mpr b)] at d
    constructor <;> linarith only [c,d]
  rintro ⟨c,d⟩ j
  rcases le_or_gt j (tick n r) with e|e
  · have f := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_le.mpr e) 2
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith only [c,f]
  have g : (tick n r:ℝ)+1 ≤ j := by exact_mod_cast e
  apply lt_of_lt_of_le _ (neg_le_abs _)
  linarith only [d,pow_le_pow_left₀ (by positivity) g 2]

theorem inside (hy : 0 < y) (v : (m:ℝ)^2 < y^2) (w : y^2 < ((m:ℝ)+1)^2) :
    (m:ℝ) < y ∧ y < (m:ℝ)+1 := by
  constructor
  · by_contra! bad
    exact v.not_ge (pow_le_pow_left₀ hy.le bad 2)
  by_contra! bad
  exact w.not_ge (pow_le_pow_left₀ (by positivity) bad 2)

theorem open_cells (hr : 2 ≤ r) (e : size r ≤ n) (f : Separated n r) :
    ((tick n r:ℝ) < forecast n r ∧ forecast n r < (tick n r:ℝ)+1) ∧
    ((tick n r:ℝ) < actual n r+2 ∧ actual n r+2 < (tick n r:ℝ)+1) := by
  have h : 0 < r := by omega
  have hn := size_two e
  obtain ⟨a,b⟩ := (separation_test hr hn).mp f
  obtain ⟨c,d⟩ := abs_lt.mp (squares hr e)
  have p := forecast_pos hn h
  have q := actual_pos e h
  constructor
  · apply inside p <;> rw [forecast_sq hn h] <;> linarith only [a,b,buffer_pos r]
  exact inside (by positivity) (by linarith only [a,c]) (by linarith only [b,d])

theorem mesh_error (hr : 2 ≤ r) (e : size r ≤ n) (f : Separated n r) :
    1 < travel n r ∧ travel n r < 3 := by
  obtain ⟨⟨a,b⟩,c,d⟩ := open_cells hr e f
  unfold actual forecast at *
  unfold travel
  constructor <;> linarith only [a,b,c,d]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
