module
public import WordBases.FoldPeakThreeChoices

/-! For every positive weight below the finite threshold, the obstruction itself is uniquely best at length three. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

open Moment

theorem four_choices (h : v.length=3) (ne : v≠[2,2,2]) :
    #(choices 0 0 0 v) ≤ 4 := by
  rw [card_choices]
  have t := (sharp v).1.lt_of_ne (fun e => ne (by
    have p := at_peak 0 v e
    rw [h] at p
    exact p))
  rw [h,show jac 3=5 by decide] at t
  omega

theorem three_less (hz : 0 < z) (u : z < critical) (h : v.length=3)
    (ne : v≠[3,0,3]) :
    Spacing.mass z v < Spacing.mass z [3,0,3] := by
  by_cases tw : v=[2,2,2]
  · subst v
    rw [show [2,2,2]=List.replicate 3 (2:ℕ) by rfl,value]
    exact (obstruction hz).mpr u
  rw [competitor]
  by_cases f : ∃ p ∈ choices 0 0 0 v, occupied p.1 + occupied p.2 < 3
  · linarith [at_most_two z h ne f,pow_pos hz 4]
  have l := u.trans separated.2
  have k : (#(choices 0 0 0 v) : ℝ) ≤ 4 := by exact_mod_cast four_choices h tw
  rw [mass_flow,flow]
  calc
    _ ≤ ∑ _ ∈ choices 0 0 0 v, z^3 := by
      refine sum_le_sum (fun p hp => pow_le_pow_of_le_one hz.le l.le (not_lt.mp ?_))
      exact fun g => f ⟨p,hp,g⟩
    _ ≤ 4*z^3 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right k (pow_pos hz _).le
    _ < _ := by
      have e : 0 < z^2 * (1-z)^2 := mul_pos (pow_pos hz _) (pow_pos (sub_pos.mpr l) _)
      linarith

theorem three_peak (hz : 0 < z) (u : z < critical) :
    peak z 3 = Spacing.mass z [3,0,3] := by
  obtain ⟨_,p,v,h,e⟩ := peak_spec hz 3
  refine le_antisymm ?_ (p _ rfl)
  rw [← e]
  by_cases ne : v=[3,0,3]
  · rw [ne]
  exact (three_less hz u h ne).le

theorem three_unique (hz : 0 < z) (u : z < critical) (h : v.length=3) :
    Spacing.mass z v = peak z 3 ↔ v=[3,0,3] := by
  rw [three_peak hz u]
  exact ⟨fun e => Classical.byContradiction fun ne => (three_less hz u h ne).ne e,congrArg (Spacing.mass z)⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
