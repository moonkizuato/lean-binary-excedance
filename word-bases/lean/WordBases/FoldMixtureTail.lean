module
public import WordBases.FoldMixtureCell

/-! A cell count differs from the predicted tail length at no more than two initial lengths. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

theorem tail_set (h : 67500 ≤ m) (x : ℝ) :
    below (endBlock m-1) (beginCell (m+1)) x =
      Ioc (max (endBlock m-1) (boundary (point m x))) (beginCell (m+1)) := by
  ext n
  rw [mem_below,mem_Ioc,max_lt_iff]
  constructor
  · rintro ⟨⟨a,b⟩,d⟩
    exact ⟨⟨a,(flat_test h (by omega : endBlock m ≤ n) b x).mp d⟩,b⟩
  rintro ⟨⟨a,d⟩,b⟩
  exact ⟨⟨a,b⟩,(flat_test h (by omega : endBlock m ≤ n) b x).mpr d⟩

theorem tail_value (h : 67500 ≤ m) (x : ℝ) :
    tally (endBlock m-1) (beginCell (m+1)) x =
      (beginCell (m+1):ℝ) - (↑(max (endBlock m-1) (boundary (point m x))):ℝ) := by
  have a := block_end h
  have b := (point_boundary m x).2
  rw [tally,tail_set h,Nat.card_Ioc,Nat.cast_sub (by omega)]

theorem cell_count (h : 67500 ≤ m) (x : ℝ) :
    |tally (beginCell m) (beginCell (m+1)) x-
        ((beginCell (m+1):ℝ)-boundary (point m x))| ≤ 2 := by
  let d := endBlock m-1
  let b := boundary (point m x)
  have p := lengths_23 m
  unfold runLength at p
  have r := (point_boundary m x).1
  have e : beginCell m ≤ d := by unfold d;omega
  have l : d ≤ beginCell (m+1) := by have := block_end h;unfold d;omega
  have g : (d:ℝ) ≤ beginCell m+(2:ℝ) := by
    exact_mod_cast (by unfold d;omega : d ≤ beginCell m+2)
  have u : (↑(max d b):ℝ) ≤ b+(2:ℝ) := by
    exact_mod_cast (by unfold b d;omega : max d b ≤ b+2)
  have v : (b:ℝ) ≤ ↑(max d b) := Nat.cast_le.mpr (le_max_right ..)
  obtain ⟨a,c⟩ := tally_range e x
  rw [tally_add e l,tail_value h,abs_le]
  constructor <;> linarith only [a,c,g,u,v]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
