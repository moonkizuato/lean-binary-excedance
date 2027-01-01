module
public import WordBases.FoldAdvanceSelection

/-! On the grid of weights j/(n-1) the translated switch and the limiting prediction have nearly equal squares. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def forecast (n r : ℕ) := ((n:ℝ)-1) * sample (junction r) n

def actual (n r : ℕ) := ((n:ℝ)-1) * threshold n r

def buffer (r : ℕ) := 45*((r:ℝ)+2)^3

def Separated (n r : ℕ) : Prop :=
  ∀ j : ℕ, buffer r < |((n:ℝ)-1)*junction r-(j:ℝ)^2|

theorem buffer_pos (r : ℕ) : 0 < buffer r := by unfold buffer;positivity

theorem forecast_pos (hn : 2 ≤ n) (hr : 0 < r) : 0 < forecast n r :=
  mul_pos (length_pos hn) (sample_spec (junction_pos hr) hn).1

theorem actual_pos (e : size r ≤ n) (hr : 0 < r) : 0 < actual n r :=
  mul_pos (length_pos (size_two e)) (cubic_switch hr e).1.pos

theorem forecast_sq (hn : 2 ≤ n) (hr : 0 < r) :
    (forecast n r)^2=((n:ℝ)-1)*junction r := by
  have a := (sample_spec (junction_pos hr) hn).2
  unfold scaled at a
  unfold forecast
  linarith only [congrArg (fun x => ((n:ℝ)-1)*x) a]

theorem actual_sq (n r : ℕ) :
    (actual n r+2)^2=((n:ℝ)-1)*shifted n (threshold n r)+4 := by
  unfold actual shifted scaled
  ring

theorem squares (hr : 2 ≤ r) (e : size r ≤ n) :
    |(actual n r+2)^2-((n:ℝ)-1)*junction r| < buffer r := by
  have h : 0 < r := by omega
  have t := (abs_lt.mp (cubic_location h e)).2
  have u : scaled n (threshold n r) < 3*(r:ℝ)+7/2 :=
    by linarith only [t,junction_high h]
  have a := mul_le_mul_of_nonneg_left (location hr e) (length_pos (size_two e)).le
  have b := mul_lt_mul_of_pos_left u (show 0 < ((r:ℝ)+2)^2 by positivity)
  have k : (2:ℝ) ≤ r := by exact_mod_cast hr
  rw [actual_sq]
  unfold width at a
  have w : |((n:ℝ)-1)*(shifted n (threshold n r)-junction r)| ≤
      ((n:ℝ)-1)*(15*((r:ℝ)+2)^2*threshold n r^2) := by
    rwa [abs_mul,abs_of_pos (length_pos (size_two e))]
  unfold scaled at b
  unfold buffer
  rw [abs_lt]
  constructor <;> linarith only [(abs_le.mp w).1,(abs_le.mp w).2,b,k,sq_nonneg (r:ℝ)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
