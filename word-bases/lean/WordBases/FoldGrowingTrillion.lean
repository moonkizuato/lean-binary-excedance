module
public import WordBases.FoldGrowingTests
public import WordBases.FoldGrowingRoot

/-! Concrete certificates near the edge of the new guarantee. The last example uses the finer, weight-dependent comparison. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem bracket_iff (hk : 0 < k) :
    guaranteed n=k ↔ size k ≤ n ∧ n < size (k+1) := by
  rw [← guaranteed_iff hk,← not_le,← guaranteed_iff (by omega : 0 < k+1)]
  omega

theorem trillion : guaranteed (10^12+1)=310 :=
  (bracket_iff (by decide : 0 < 310)).mpr (by norm_num [size])

theorem trillion_segment : Segment (10^12+1) 310 := by
  rw [← trillion]
  exact guaranteed_segment (by norm_num)

theorem edge_310 :
    size 310=995207675905 ∧ guaranteed 995207675904=309 ∧ guaranteed 995207675905=310 := by
  rw [bracket_iff (by decide : 0 < 309),bracket_iff (by decide : 0 < 310)]
  norm_num [size]

theorem large_segment : guaranteed (10^18+1)=31248 :=
  (bracket_iff (by decide : 0 < 31248)).mpr (by norm_num [size])

set_option exponentiation.threshold 512 in
theorem neighbor_values :
    841307/1000 < junction 309 ∧ junction 309 < 841308/1000 ∧
    844026/1000 < junction 310 ∧ junction 310 < 844027/1000 := by
  norm_num [junction]

theorem trillion_only : Only (10^12+1) (2903/10^8) 310 := by
  apply count_at (by decide) (by norm_num [size]) (by norm_num)
  · right; left
    norm_num [scaled]
    linarith only [neighbor_values.2.1]
  left
  norm_num [scaled]
  linarith only [neighbor_values.2.2.1]

theorem trillion_close :
    scaled (10^12+1) (58027/(2*10^9)) < junction 309+1/2 ∧
    Only (10^12+1) (58027/(2*10^9)) 310 := by
  constructor
  · norm_num [scaled]
    linarith only [neighbor_values.1]
  apply count_at (by decide) (by norm_num [size]) (by norm_num)
  · right; right
    norm_num [scaled]
    linarith only [neighbor_values.2.1]
  left
  norm_num [scaled]
  linarith only [neighbor_values.2.2.1]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
