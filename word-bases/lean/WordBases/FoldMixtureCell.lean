module
public import WordBases.FoldMixtureBoundary

/-! On the constant part of a cell the discrepancy decreases with the forecast. A clipped affine function specifies the exact tail. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

def point (m : ℕ) (x : ℝ) :=
  (m:ℝ)+1-share (residual3 (m+1)) x

theorem point_mem (m : ℕ) (x : ℝ) : (m:ℝ) ≤ point m x ∧ point m x ≤ (m:ℝ)+1 := by
  have u := share_mem (residual3 (m+1)) x
  unfold point
  constructor <;> linarith only [u]

theorem point_boundary (m : ℕ) (x : ℝ) :
    beginCell m ≤ boundary (point m x) ∧ boundary (point m x) ≤ beginCell (m+1) := by
  obtain ⟨l,r⟩ := point_mem m x
  rw [← boundary_nat,← boundary_nat,Nat.cast_add,Nat.cast_one]
  exact ⟨boundary_mono (Nat.cast_nonneg _) l,boundary_mono ((Nat.cast_nonneg _).trans l) r⟩

theorem clip_test (l : 0 ≤ p) (u : p < 1) :
    e+62*p < x ↔ p < share e x := by
  rw [share,lt_div_iff₀ (by norm_num),clip,lt_max_iff,lt_min_iff]
  have a : ¬p*62 < 0 := by linarith only [l]
  have b : p*62 < 62 := by linarith only [u]
  rw [or_iff_right a,and_iff_right b]
  constructor <;> intro h <;> linarith only [h]

theorem flat_value (h : 67500 ≤ m) (a : endBlock m ≤ n) (b : n ≤ beginCell (m+1)) :
    discrepancy n = residual3 (m+1)+62*((m:ℝ)+1-forecast n 2) := by
  rw [discrepancy,flat h a b,residual3,Nat.cast_add,Nat.cast_one]
  ring

theorem flat_test (h : 67500 ≤ m) (a : endBlock m ≤ n) (b : n ≤ beginCell (m+1))
    (x : ℝ) : discrepancy n < x ↔ boundary (point m x) < n := by
  have r := (lengths_23 m).1
  unfold runLength at r
  have v := begin_bound h
  have hn : 2 ≤ n := by omega
  have u := (begin_lt hn).mp (by omega : beginCell m < n)
  have l := le_of_not_gt (mt ((begin_lt (m:=m+1) hn).mpr) (not_lt.mpr b))
  rw [Nat.cast_add,Nat.cast_one] at l
  rw [flat_value h a b,clip_test (by linarith only [l]) (by linarith only [u]),
    boundary_lt ((Nat.cast_nonneg _).trans (point_mem m x).1) hn,point]
  constructor <;> intro g <;> linarith only [g]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
