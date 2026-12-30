module
public import WordBases.FoldEndsSpill

/-! Split the central transfer into a double jump and two disjoint one-sided cases. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

variable {l : ℕ}

theorem table_le (hz : 0 < z) (ha : 0 < a) (hb : 0 < b) (l k i j : ℕ) :
    table z l k i j a b ≤ table z 0 0 i j a b := by
  rw [table,table]
  refine sum_le_sum (fun p hp => mul_le_mul
    (border_le hz (by rw [mem_antidiagonal.mp hp];exact ha) l)
    (sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left
      (border_le hz (by rw [mem_antidiagonal.mp hr];exact hb) k)
      (bridge_nn hz ..))) ?_ (border_nn hz ..))
  exact sum_nonneg (fun _ _ => mul_nonneg (bridge_nn hz ..) (border_nn hz ..))

theorem arrow_split (z : ℝ) (p r : State) (i j : ℕ) :
    border z 0 p * (bridge z i j p r * border z 0 r) =
      z^2*((if ready i p then border z 0 p else 0)*(if ready j r then border z 0 r else 0)) +
      z*(if arrow i j p r then border z 0 p * border z 0 r else 0) +
      z*(if arrow j i r p then border z 0 r * border z 0 p else 0) := by
  have rev : link j i r p ↔ link i j p r := ⟨link_flip,link_flip⟩
  simp only [bridge,arrow,rev]
  by_cases h : link i j p r
  · have g := link_toggle h
    by_cases e : ready j r <;> simp [h,g,e] <;> ring
  simp only [h, and_false, ite_false, ready]
  split_ifs <;> first | omega | ring

theorem decompose (z : ℝ) (i j a b : ℕ) :
    table z 0 0 i j a b =
      z^2*(inside z i a*inside z j b) + z*spill z i j a b + z*spill z j i b a := by
  have h : spill z j i b a =
      ∑ p ∈ antidiagonal a, ∑ r ∈ antidiagonal b,
        if arrow j i r p then border z 0 r * border z 0 p else 0 := by
    rw [spill,sum_comm]
  rw [h,table,inside,inside,sum_mul_sum,spill]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun p _ => sum_congr rfl (fun r _ => arrow_split z p r i j))

theorem spill_cost (hz : 0 < z) (low : z ≤ 1/32) (ha : 0 < a) (hb : 0 < b) (i j : ℕ) :
    spill z i j a b ≤ z * (6/5) * (rate z i - inside z i a) := by
  rcases le_or_gt a i with e|e
  · rw [spill_zero z e,inside_eq z ha e]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (rate_le hz e))
  exact (spill_short hz low e hb j).le

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
