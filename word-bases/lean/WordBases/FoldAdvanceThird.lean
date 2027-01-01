module
public import WordBases.FoldAdvanceLabel

/-! Two mesh points in the usual case and exactly three in a specified short interval. Strict endpoints also handle a perfect square. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def betweenSet (n r : ℕ) : Set ℕ :=
  {j | threshold n r < mesh n j ∧ mesh n j < sample (junction r) n}

def shortBlock (m n : ℕ) : Prop := 4*m^2 < level n ∧ level n ≤ 4*m^2+65

theorem second_between (e : 675000001 ≤ n) (j : ℕ) :
    j ∈ betweenSet n 2 ↔ 4*j^2 < level n ∧ level n ≤ 4*(j+2)^2+65 := by
  simp only [betweenSet,Set.mem_ofPred_eq,(cut_iff e j).1,
    nominal_mesh (show 2 ≤ n by omega),and_comm]

theorem second_interval (e : 675000001 ≤ n) (g : tick n 2=m) :
    betweenSet n 2 =
      ↑(Icc (if level n ≤ 4*m^2+65 then m-2 else m-1)
        (if 4*m^2 < level n then m else m-1)) := by
  have t := tick_min e
  ext j
  rw [second_between e,below_forecast g,above_cut e g,mem_coe,mem_Icc]
  split_ifs <;> omega

theorem second_count (e : 675000001 ≤ n) (g : tick n 2=m) :
    (betweenSet n 2).ncard =
      if 4*m^2 < level n ∧ level n ≤ 4*m^2+65 then 3 else 2 := by
  have t := tick_min e
  rw [second_interval e g,Set.ncard_coe_finset,Nat.card_Icc]
  split_ifs <;> omega

theorem second_three (e : 675000001 ≤ n) :
    (betweenSet n 2).ncard=3 ↔ shortBlock (tick n 2) n := by
  rw [second_count e rfl,shortBlock]
  split <;> simp_all

theorem unique_label (e : 67500 ≤ m) (a : shortBlock m n) : tick n 2=m := by
  have t := far_apart e
  exact (second_cell n m).mpr ⟨a.1.le,a.2.trans_lt t⟩

theorem three_iff (e : 675000001 ≤ n) :
    (betweenSet n 2).ncard=3 ↔ ∃ m : ℕ, 67500 ≤ m ∧ shortBlock m n := by
  rw [second_three e]
  exact ⟨fun t => ⟨_,tick_min e,t⟩,fun ⟨_,h,t⟩ => by rwa [unique_label h t]⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
