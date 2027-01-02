module
public import WordBases.FoldMixtureCode

/-! No excess paid on a complete rise can be recovered later. The competitor may be chosen for just the given finite horizon. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem stops_order (p : i ≤ j) : endBlock i ≤ endBlock j := by
  have h := Nat.pow_le_pow_left p 2
  unfold endBlock
  omega

theorem after_stop (h : 67500 ≤ i) (s : i+1 ≤ j) (q : Tracks dft (beginCell j)) :
    variation follow (beginCell j)-variation follow (endBlock i) ≤
    variation dft (beginCell j)-variation dft (endBlock i) := by
  induction j, s using Nat.le_induction with
  | base => exact fall_compare h (block_end h).le le_rfl q
  | succ k p ih =>
    have r := cells_mono (Nat.le_succ k)
    linarith only [ih (tracks_mono q r),from_left (by omega : 67500 ≤ k) r le_rfl q]

theorem stop_compare (h : 67500 ≤ i) (s : endBlock i ≤ M) (q : Tracks dft M) :
    variation follow M-variation follow (endBlock i) ≤
    variation dft M-variation dft (endBlock i) := by
  have p := ((begin_bound h).trans (begin_before i).le).trans s
  obtain ⟨a,b,c⟩ := covering_cell p
  rcases le_or_gt (tick M 2) i with v|v
  · exact fall_compare h s (c.trans (cells_mono (by omega))) q
  linarith only [after_stop h v (tracks_mono q b),from_left a b c q]

theorem forced (h : 67500 ≤ i) (s : endBlock i ≤ M) (q : Tracks dft M)
    (v : variation dft M ≤ variation follow M) :
    dft (beginCell i)=targetShift (beginCell i)+1/2 ∧
    dft (endBlock i)=targetShift (endBlock i)-1/2 := by
  have a := begin_bound h
  have b := (begin_before i).le
  have u := abs_le.mp (q _ a (b.trans s))
  have w := abs_le.mp (q _ (a.trans b) s)
  have e := (rise_run a b (fun _ => up h)).2
  rw [turn_up h,start_turn h] at e
  have t := (abs_le.mp (var_change dft a b)).2
  have x := min_complete h (tracks_mono q (b.trans s))
  have y := stop_compare h s q
  constructor <;> linarith only [u,w,e,t,x,y,v]

theorem forced_bits (rule : ℕ → Bool) (h : 67500 ≤ i) (s : endBlock i ≤ M)
    (q : Fits (chosen rule dft) M) (v : variation dft M ≤ variation follow M) :
    rule (fullCount i)=true ∧ rule (fullCount (i+1)-1)=false := by
  obtain ⟨l,r⟩ := forced h s (fits_tracks (chosen_near _ _) q) v
  have b := begin_bound h
  have e := (begin_before i).le
  have u := (upper_iff rule l).mp (q _ b (e.trans s))
  rw [begin_value h] at u
  refine ⟨u,(lower_iff rule r ?_).mp (q _ (b.trans e) s)⟩
  rw [end_value h,full_next h]
  have := lengths_23 i
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
