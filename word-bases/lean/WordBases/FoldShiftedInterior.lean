module
public import WordBases.FoldShiftedBudget

/-! Positivity of both links follows from the value of the suffix, without any assumptions on its digits. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

def slots (z : ℝ) (s j i : ℕ) := (#(core s j i):ℝ)*z^2

def debt (z : ℝ) (s j i : ℕ) := (loss s j i:ℝ)*z^2

theorem debt_nn (z : ℝ) (s j i : ℕ) : 0 ≤ debt z s j i := by
  unfold debt
  positivity

theorem slots_nn (z : ℝ) (s j i : ℕ) : 0 ≤ slots z s j i := by
  unfold slots
  positivity

theorem slots_debt (z : ℝ) (s j i : ℕ) :
    slots z s j i + debt z s j i = ((i-j:ℕ):ℝ)*z^2 := by
  rw [slots,debt,← add_mul,← Nat.cast_add,capacity]

theorem width_bound (h : Regime B n z) (hi : i < n) (j : ℕ) :
    ((i-j:ℕ):ℝ)*z^2 ≤ ceiling B :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : i-j ≤ n))
    (sq_nonneg z)).trans (h.size.trans (cap_size B))

theorem band_bound (h : Regime B n z) (e : i+ls.length=n) (j s : ℕ) (p : j < i) :
    band z i j s ls ≤ ceiling B :=
  ((estimate h e).bound j p s).trans (h.capped (by omega))

theorem band_skip (z : ℝ) (i j s l : ℕ) (ls : List ℕ) :
    band z i j s (List.replicate l 0 ++ ls)=band z (i+l) j s ls := by
  simp only [band,SparseEnds.volume,zeros]

theorem through_link (h : Fine B n z) (hw : 0 < w) (e : i+1+ls.length=n)
    (a : budget B (r+1) ≤ band z i j s (w::ls)) :
    0 < #(core s j i) ∧ reserve B/ceiling B ≤ slots z s j i ∧
    budget B r ≤ band z (i+1) i (s+w) ls := by
  have x := width_bound h.toRegime (by omega : i < n) j
  rw [← slots_debt z s] at x
  have y := band_bound h.toRegime e i (s+w) (by omega)
  have d := volume_step (i:=i) h.pos hw (filter_subset (past j) (antidiagonal s)) (le_refl _) ls
  have p := (estimate h.toRegime e).full (s+w)
  have u := h.large (by linarith only [x,debt_nn z s j i] : slots z s j i ≤ ceiling B) y
    (slots_nn ..) (band_nn h.pos ..) (a.trans (d.trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left p (by have := h.pos;positivity)))))
  refine ⟨?_,u⟩
  have q := lt_of_lt_of_le (div_pos (reserve_pos B) (ceiling_pos B)) u.1
  by_contra! f
  rw [slots,Nat.eq_zero_of_le_zero f,Nat.cast_zero,zero_mul] at q
  exact q.false

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
