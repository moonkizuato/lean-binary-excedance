module
public import WordBases.FoldMixtureMinimum

/-! Exact price at the end of each cell. The only unevaluated sum is twice the change of the trend across each short block. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def toll (m : ℕ) := 2*(trend (endBlock m)-trend (beginCell m))

def paid (m : ℕ) := ∑ i ∈ Ico 67500 m, toll i

theorem price_rise (h : 67500 ≤ m) :
    variation follow (endBlock m)-variation follow (beginCell m)=
      (runLength m:ℝ)-1-toll m/2 := by
  have q := (rise_run (begin_bound h) (begin_before m).le (fun _ => up h)).2
  rw [turn_up h,start_turn h] at q
  unfold toll
  linarith only [q,rise_difference h]

theorem price_fall (h : 67500 ≤ m) :
    variation follow (beginCell (m+1))-variation follow (endBlock m)=
      trend (beginCell (m+1))-trend (endBlock m)-1 := by
  have a := (begin_bound h).trans (begin_before m).le
  have q := (fall_run a (block_end h).le (fun _ => down h)).2
  rw [turn_up h,turn_down h] at q
  linarith only [q,fall_difference h]

theorem price_cell (h : 67500 ≤ m) :
    variation follow (beginCell (m+1))-variation follow (beginCell m)=
      (runLength m:ℝ)-2+trend (beginCell (m+1))-trend (beginCell m)-toll m := by
  have p := price_rise h
  unfold toll at p ⊢
  linarith only [p,price_fall h]

theorem initial_trend : trend 675000001=0 := by
  have a := prediction_level (by decide : 2 ≤ 675000001)
  have b := forecast_pos (by decide : 2 ≤ 675000001) (by decide : 0 < 2)
  rw [cast_level (by decide),Nat.cast_ofNat] at a
  have q : forecast 675000001 2=67500 := by
    rcases lt_trichotomy (forecast 675000001 2) 67500 with l|l|l
    · linarith only [a,pow_lt_pow_left₀ l b.le (by decide : 2 ≠ 0)]
    · exact l
    linarith only [a,pow_lt_pow_left₀ l (by norm_num) (by decide : 2 ≠ 0)]
  rw [trend,q]
  norm_num

theorem paid_next (h : 67500 ≤ m) : paid (m+1)=paid m+toll m :=
  sum_Ico_succ_top h _

theorem price_identity (h : 67500 ≤ m) :
    variation follow (beginCell m)=
      (fullCount m:ℝ)-2*((m:ℝ)-67500)+trend (beginCell m)-paid m := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [show beginCell 67500=675000001 by decide,initial_trend]
    norm_num [variation,paid,fullCount]
  | succ k p ih =>
    rw [full_next p,paid_next p,Nat.cast_add,Nat.cast_succ]
    linarith only [ih,price_cell p]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
