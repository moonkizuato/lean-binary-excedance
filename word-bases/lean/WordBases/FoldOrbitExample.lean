module
public import WordBases.FoldOrbitTrap

/-! The nearby two-gap tie is located inside an explicit interval of width ten to the minus twenty-eight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def lowerTick : ℝ := 999952781003324042211893/10^28
def upperTick : ℝ := 999952781003324042211894/10^28

theorem narrow :
    Zone 675054001 lowerTick ∧ Zone 675054001 upperTick ∧
    lowerTick < upperTick ∧ upperTick-lowerTick=1/10^28 := by
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> norm_num [lowerTick,scaled]
  · constructor <;> norm_num [upperTick,scaled]
  · norm_num [lowerTick,upperTick]
  norm_num [lowerTick,upperTick]

theorem narrow_centers :
    center 675054001 lowerTick=225011333 ∧ center 675054001 upperTick=225011333 := by
  refine ⟨center_eq narrow.1 ?_ ?_,center_eq narrow.2.1 ?_ ?_⟩ <;>
    norm_num [lowerTick,upperTick,mid,scaled,rate]

theorem narrow_winners : Only 675054001 lowerTick 3 := by
  apply strict_winner narrow.1
  apply lt_of_lt_of_le _ (le_max_left ..)
  rw [narrow_centers.1]
  norm_num [lowerTick,value,balanced_score,splitValue,SparseEnds.lower,higher,rate,gapSize]

theorem narrow_label : 225011333 ∈ labels 675054001 lowerTick upperTick := by
  rw [in_labels narrow.1]
  constructor
  · rw [← narrow_centers.1,← not_le,← compare_right narrow.1,narrow_centers.1]
    norm_num [jumpTest,lowerTick,gapSize]
  rw [← narrow_centers.2,← not_le,← compare narrow.2.1,narrow_centers.2]
  norm_num [jumpTest,upperTick,gapSize]

theorem narrow_example :
    let z := move 675054001 225011333
    lowerTick < z ∧ z < upperTick ∧
    (∀ q : ℚ, z^2 ≠ (q:ℝ)) ∧
    {ls | Best 675054001 z ls}.ncard=2 ∧
    ∀ ls, Best 675054001 z ls ↔
      ls=word 225011333 225031334 225011333 ∨ ls=word 225011334 225031332 225011334 := by
  obtain ⟨p,q,t,_⟩ := narrow
  have g := narrow_winners.wins p.pos
  obtain ⟨h,u,_⟩ := move_spec p q g t narrow_label
  obtain ⟨_,a,b⟩ := move_data p q g t narrow_label
  exact ⟨h.1,h.2.1,square_irrational (between p q h.1.le h.2.1.le) u,a,b⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
