module
public import WordBases.FoldMixtureExcursion
public import WordBases.FoldMixtureDescent

/-! The two turns in every cell force the projected path onto opposite endpoints of the allowed intervals. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem count_rise (h : 67500 ≤ m) (p : beginCell m ≤ n) (q : n < endBlock m) :
    count3 (n+1)=count3 n+1 := by
  rw [count_in_block h (block_iff.mpr ⟨(by omega : beginCell m < n+1), q⟩)]
  rcases eq_or_lt_of_le p with e|e
  · rw [← e,begin_value h]
    omega
  rw [count_in_block h (block_iff.mpr ⟨e,q.le⟩)]
  omega

theorem up (h : 67500 ≤ m) (p : beginCell m ≤ n) (q : n < endBlock m) :
    targetShift n ≤ targetShift (n+1) := by
  have l := begin_bound h
  rw [targetShift,targetShift,count_rise h p q,Nat.cast_add,Nat.cast_one]
  linarith only [trend_mono (by omega) p,trend_mono (by omega : 2 ≤ n+1)
    (show n+1 ≤ endBlock m from q),(trend_changes h).1]

theorem down (h : 67500 ≤ m) (p : endBlock m ≤ n) (q : n < beginCell (m+1)) :
    targetShift (n+1) ≤ targetShift n := by
  have l := begin_bound h
  have r := begin_before m
  rw [targetShift,targetShift,flat h (by omega : endBlock m ≤ n+1) q,flat h p q.le]
  linarith only [trend_mono (by omega : 2 ≤ n) (Nat.le_succ n)]

theorem turn_up (h : 67500 ≤ m) :
    follow (endBlock m)=targetShift (endBlock m)-1/2 := by
  have a := begin_bound h
  have c := (abs_le.mp (follow_tracks _ _ a le_rfl)).2
  have t := (excursions h).1
  rw [(rise_run a (begin_before m).le (fun _ => up h)).1,max_eq_left (by linarith only [c,t])]

theorem turn_down (h : 67500 ≤ m) :
    follow (beginCell (m+1))=targetShift (beginCell (m+1))+1/2 := by
  have a := (begin_bound h).trans (begin_before m).le
  have c := (abs_le.mp (follow_tracks _ _ a le_rfl)).1
  have t := (excursions h).2
  rw [(fall_run a (block_end h).le (fun _ => down h)).1,min_eq_left (by linarith only [c,t])]

theorem start_turn (h : 67500 ≤ m) :
    follow (beginCell m)=targetShift (beginCell m)+1/2 := by
  rcases eq_or_lt_of_le h with e|e
  · rw [← e,show beginCell 67500=675000001 by decide,first_follow]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact turn_down (by omega)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
