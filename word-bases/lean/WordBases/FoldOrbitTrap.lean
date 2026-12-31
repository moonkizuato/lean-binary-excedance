module
public import WordBases.FoldOrbitSquare

/-! Exact arithmetic for a rational counterexample to nearest-integer rounding. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem strict_winner (h : Zone n z) (w : splitValue z n < four n z) :
    Only n z 3 := by
  intro ls l e
  rcases ranks h l e with g|g
  · exact (w.not_ge ((three_iff h).mp ⟨ls,l,e,g⟩)).elim
  exact g

theorem trap_zone : Zone 675054001 (5/50002) := by
  constructor <;> norm_num [scaled]

theorem trap_center : center 675054001 (5/50002)=225011333 ∧
    axis 675054001 (5/50002)=225011333+2/5 := by
  refine ⟨center_eq trap_zone ?_ ?_,?_⟩ <;> norm_num [axis,mid,rate,scaled]

theorem trap_race : splitValue (5/50002) 675054001 < four 675054001 (5/50002) := by
  apply lt_of_lt_of_le _ (le_max_right ..)
  rw [trap_center.1]
  norm_num [value,balanced_score,splitValue,SparseEnds.lower,higher,rate,gapSize]

theorem rounding_trap :
    ∀ ls, Best 675054001 (5/50002) ls ↔ ls=word 225011334 225031332 225011334 := by
  have t := trap_zone
  have g := strict_winner t trap_race
  have v := unique_upper t g (by rw [trap_center.1];norm_num [jumpTest,gapSize])
  have l := (option_data t (Or.inr rfl : Pair 675054001 (5/50002)
    (center 675054001 (5/50002)+1))).1
  rw [trap_center.1] at l v
  intro ls
  constructor
  · exact fun h => (v ls h.1).mp h.2
  rintro rfl
  exact ⟨l,(v _ l).mpr rfl⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
