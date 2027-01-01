module
public import WordBases.FoldAdvancePrediction
public import WordBases.FoldAdvanceTrillion
public import WordBases.FoldAdvanceInverse

/-! Concrete decisions at a trillion sites, and exact counts at the second change. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem certify_tick (hn : 2 ≤ n) (hr : 2 ≤ r)
    (a : (m:ℝ)^2+buffer r < ((n:ℝ)-1)*junction r)
    (b : ((n:ℝ)-1)*junction r+buffer r < ((m:ℝ)+1)^2) :
    tick n r=m ∧ Separated n r := by
  have t := buffer_pos r
  have l := (tick_test hr hn m).mpr (by linarith only [a,t])
  have v : tick n r < m+1 := by
    by_contra! bad
    have d := (tick_test hr hn _).mp bad
    rw [Nat.cast_succ] at d
    linarith only [b,d,t]
  have e : tick n r=m := by omega
  rw [separation_test hr hn,e]
  exact ⟨rfl,a,b⟩

theorem tick_fifty : tick (10^12+1) 50=11716270 ∧ Separated (10^12+1) 50 := by
  apply certify_tick (by norm_num) (by decide) <;> norm_num [buffer,junction]

theorem fifty_gap (j : ℕ) :
    j ∈ betweenSet (10^12+1) 50 ↔ j=11716269 ∨ j=11716270 := by
  rw [betweenSet,Set.mem_ofPred_eq]
  rw [two_points (by decide) (by norm_num [size]) tick_fifty.2,tick_fifty.1]

theorem fifty_answers :
    Only (10^12+1) (11716268/10^12) 50 ∧ Only (10^12+1) (11716269/10^12) 51 ∧
    Only (10^12+1) (11716270/10^12) 51 ∧ Only (10^12+1) (11716271/10^12) 51 := by
  have v := readout (by decide) (by norm_num [size]) tick_fifty.2
  rw [tick_fifty.1] at v
  norm_num [mesh] at v ⊢
  exact v

theorem trillion_early :
    ∀ r : ℕ, 0 < r → r ≤ 113 → threshold (10^12+1) r < sample (junction r) (10^12+1) ∧
      Only (10^12+1) (sample (junction r) (10^12+1)) (r+1) :=
  (early_prefix (by decide : 2 ≤ 113) (by norm_num [size]) (by norm_num)).2

theorem trillion_count : count3 (10^12)=5810954 := by
  have a : tick (10^12) 2=2598076 := (second_cell _ _).mpr (by norm_num [level])
  rw [count3,ite_eq_left (by norm_num)]
  dsimp only
  rw [a]
  decide

theorem trillion_rank : nth3 (10^12)=28095742320404421082979 := by decide

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
