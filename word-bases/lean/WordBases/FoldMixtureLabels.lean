module
public import WordBases.FoldMixtureRule

/-! Only block boundary counts can occur at the upper end of the band. A lower tie has its address strictly between consecutive boundary counts. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem trend_strict (a : 2 ≤ i) (b : i < j) : trend i < trend j := by
  have h := sqrt_coordinate_mono a b.le
  have t : (level i:ℝ) < level j := Nat.cast_lt.mpr (by unfold level;omega)
  rw [prediction_level a,prediction_level (a.trans b.le)] at t
  have u := lt_of_le_of_ne h (fun e => by rw [e] at t;exact t.false)
  unfold trend
  linarith only [u]

theorem high_label (a : 675000001 ≤ n) (q : follow n=targetShift n+1/2) :
    ∃ m : ℕ, 67500 ≤ m ∧ count3 n=fullCount m := by
  obtain ⟨h,p,r⟩ := covering_cell a
  rcases le_total (endBlock (tick n 2)) n with l|l
  · exact ⟨_,Nat.le.step h,flat h l r⟩
  rcases eq_or_lt_of_le p with t|t
  · exact ⟨_,h,(congrArg count3 t.symm).trans (begin_value h)⟩
  have v := (rise_run (begin_bound h) p (fun _ u w => up h u (w.trans_le l))).1
  rw [start_turn h,q] at v
  have g : targetShift n ≤ targetShift (beginCell (tick n 2)) := by
    have e := (le_max_iff.mp v.le)
    rcases e with e|e <;> linarith only [e]
  rw [targetShift,targetShift,begin_value h,count_in_block h (block_iff.mpr ⟨t,l⟩),
    Nat.cast_add] at g
  have i : (1:ℝ) ≤ ↑(n-beginCell (tick n 2):ℕ) := by exact_mod_cast (by omega : 1 ≤ n-beginCell (tick n 2))
  linarith only [g,i,trend_mono (by omega) l,(trend_changes h).1]

theorem low_in_rise (h : 67500 ≤ m) (p : beginCell m ≤ n) (l : n ≤ endBlock m)
    (q : follow n=targetShift n-1/2) :
    fullCount m+2 ≤ count3 n ∧ count3 n ≤ fullCount (m+1) := by
  have e := (rise_run (begin_bound h) p (fun _ u w => up h u (w.trans_le l))).1
  rw [start_turn h,q] at e
  have u : targetShift (beginCell m)+1/2 ≤ targetShift n-1/2 :=
    e.symm ▸ le_max_right _ _
  have t : beginCell m < n := lt_of_le_of_ne p (fun d => by rw [d] at u;linarith only [u])
  have b := begin_bound h
  rw [targetShift,targetShift,begin_value h] at u
  have c : (fullCount m:ℝ)+1 < (count3 n:ℝ) :=
    by linarith only [u,trend_strict (by omega) t]
  have d : fullCount m+1 < count3 n := by exact_mod_cast c
  exact ⟨d,(count3_mono l).trans_eq (end_value h)⟩

theorem low_label (a : 675000001 ≤ n) (q : follow n=targetShift n-1/2) :
    ∃ m k : ℕ, 67500 ≤ m ∧ count3 n=k+1 ∧ fullCount m < k ∧ k < fullCount (m+1) := by
  obtain ⟨h,p,r⟩ := covering_cell a
  rcases le_or_gt n (endBlock (tick n 2)) with l|l
  · obtain ⟨u,v⟩ := low_in_rise h p l q
    exact ⟨tick n 2,count3 n-1,h,by omega,by omega,by omega⟩
  have b := (begin_bound h).trans (begin_before _).le
  have e := (fall_run b l.le (fun _ x y => down h x (y.trans_le r))).1
  rw [turn_up h,q] at e
  have s : targetShift (endBlock (tick n 2)) ≤ targetShift n := by
    rcases min_le_iff.mp e.ge with g|g <;> linarith only [g]
  rw [targetShift,targetShift,end_value h,flat h l.le r] at s
  linarith only [s,trend_strict (by omega) l]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
