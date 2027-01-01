module
public import WordBases.FoldAdvanceTests

/-! An old unresolved interval now has a definite answer. The nearby weight with one more occupied site gives a separate check. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem previous_ceiling : junction 308 < 840 := by
  linarith only [junction_step (by decide : 2 ≤ 308),neighbor_values.2.1]

theorem unresolved :
    |scaled (10^12+1) (29/10^6)-junction 309| < 1/2 ∧
    |scaled (10^12+1) (29/10^6)-junction 309| < 51*(309+2)*(29/10^6) := by
  norm_num [scaled,abs_lt]
  constructor <;> constructor <;> linarith only [neighbor_values.1,neighbor_values.2.1]

theorem trillion_310 : Only (10^12+1) (29/10^6) 309 := by
  apply exact_sites (by decide) (by norm_num [size]) (by norm_num)
  · norm_num [shifted,scaled,width]
    linarith only [previous_ceiling]
  norm_num [shifted,scaled,width]
  linarith only [neighbor_values.1]

set_option exponentiation.threshold 512 in
theorem trillion_bracket :
    290052844039/10^16 < threshold (10^12+1) 309 ∧
    threshold (10^12+1) 309 < 290053264854/10^16 := by
  constructor
  · apply before (by decide) (by norm_num [size])
    norm_num [scaled,shifted,width,junction]
  apply after (by decide) (by norm_num [size]) (by norm_num)
  norm_num [scaled,shifted,width,junction]

set_option exponentiation.threshold 512 in
theorem final_bracket :
    290521048178/10^16 < threshold (10^12+1) 310 ∧
    threshold (10^12+1) 310 < 290521472386/10^16 := by
  constructor
  · apply before (by decide) (by norm_num [size])
    norm_num [scaled,shifted,width,junction]
  apply after (by decide) (by norm_num [size]) (by norm_num)
  norm_num [scaled,shifted,width,junction]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
