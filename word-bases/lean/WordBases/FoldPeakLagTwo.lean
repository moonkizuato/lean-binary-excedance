module
public import WordBases.FoldPeakLag

/-! The two-step split. Classify its outside branches by the second target digit. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem lag_two (h : Bound z (x::v)) (j : Bound z v) (hz : Zone z) (ha : a < i)
    (e : w=(i-a)+(i-i)+2) :
    ∃ r, flow z i a i (w::x::v) ≤ row z (v.length+2) r := by
  rw [split_two z _ ha.le le_rfl e]
  have u := h.out_le hz ha.le (show 3 ≤ 2+(i-a) by omega) (by omega)
  have g := h.out_le hz (le_refl i) (show 2 ≤ 2+(i-i) by omega) (by omega)
  have f := h.raw (i:=i) (a:=i+1) (b:=i+1) (q:=1) hz (by omega)
  simp only [List.length_cons] at u g f
  have m := mul_le_mul_of_nonneg_left f (sq_nonneg z)
  by_cases p : x=0
  · refine ⟨.stall,?_⟩
    have l := j.raw (i:=i+1) (a:=i+1) (b:=i+1) (q:=1) hz (by omega)
    rw [← cap_succ] at l
    rw [p,flow_zero,row]
    rw [p] at u g
    linarith [mul_le_mul_of_nonneg_left l (sq_nonneg z)]
  by_cases q : x ≤ 2
  · refine ⟨.short,?_⟩
    rw [out_miss z _ ha (by omega) q,row]
    linarith
  by_cases t : x=3
  · subst x
    refine ⟨.three,?_⟩
    rw [row]
    linarith [out_three j hz ha.le,out_three j hz (le_refl i)]
  refine ⟨.long,?_⟩
  rw [row]
  linarith [out_long (i:=i) j hz (show 4 ≤ x by omega)]

theorem lag_cases (h : Bound z (x::v)) (j : Bound z v) (hz : Zone z) (ha : a < i)
    (w : ℕ) : ∃ r, flow z i a i (w::x::v) ≤ row z (v.length+2) r := by
  by_cases p : w=0
  · refine ⟨.zero,?_⟩
    rw [p,flow_zero,row]
    exact h.raw hz (by omega)
  by_cases q : w ≤ (i-a)+(i-i)+1
  · exact ⟨.short,lag_thin h hz ha (by omega) q⟩
  by_cases u : w=(i-a)+(i-i)+2
  · exact lag_two h j hz ha u
  by_cases r : w=(i-a)+(i-i)+3
  · exact ⟨.odd,lag_odd h hz ha r⟩
  by_cases s : w=(i-a)+(i-i)+4
  · exact ⟨.even,lag_even h hz ha s⟩
  exact ⟨.far,lag_far (d:=w-(i-a)) h hz ha (by omega) (by omega)⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
