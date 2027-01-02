module
public import WordBases.FoldMixtureRun

/-! The running projection incurs exactly the necessary drop on a falling segment. Every competitor must pay at least the net displacement minus one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

theorem fall_run (h : 675000001 ≤ i) (p : i ≤ j)
    (q : ∀ n : ℕ, i ≤ n → n < j → targetShift (n+1) ≤ targetShift n) :
    follow j=min (targetShift j+1/2) (follow i) ∧
    variation follow j-variation follow i=follow i-follow j := by
  induction j, p using Nat.le_induction with
  | base =>
    have a := (abs_le.mp (follow_tracks i i h le_rfl)).2
    exact ⟨(min_eq_right (by linarith only [a] : follow i ≤ targetShift i+1/2)).symm,by ring⟩
  | succ n r ih =>
    obtain ⟨a,b⟩ := ih (fun k u v => q k u (by omega))
    have c := q n r (Nat.lt_succ_self _)
    have d := fall_step (h.trans r) c
    refine ⟨?_,?_⟩
    · rw [d,a,← min_assoc,min_eq_left (by linarith only [c] :
        targetShift (n+1)+1/2 ≤ targetShift n+1/2)]
    have t : follow (n+1) ≤ follow n := d.symm ▸ min_le_right _ _
    have e := var_step follow (h.trans r)
    rw [abs_of_nonpos (sub_nonpos.mpr t)] at e
    linarith only [b,e]

theorem competitor (h : 675000001 ≤ i) (p : i ≤ j) (q : Tracks dft j) :
    max 0 (|targetShift j-targetShift i|-1) ≤ variation dft j-variation dft i := by
  have l := abs_le.mp (q i h p)
  have r := abs_le.mp (q j (h.trans p) le_rfl)
  have t := abs_le.mp (var_change dft h p)
  refine max_le (sub_nonneg.mpr (var_le dft h p)) ?_
  rw [sub_le_iff_le_add,abs_le]
  constructor <;> linarith only [l,r,t]

theorem cheapest_rise (h : 675000001 ≤ i) (p : i ≤ j)
    (a : follow i=targetShift i+1/2)
    (q : ∀ n : ℕ, i ≤ n → n < j → targetShift n ≤ targetShift (n+1)) :
    variation follow j-variation follow i=max 0 (targetShift j-targetShift i-1) := by
  obtain ⟨g,t⟩ := rise_run h p q
  rw [t,g,a]
  rcases le_total (targetShift j-1/2) (targetShift i+1/2) with e|e
  · rw [max_eq_right e,sub_self,max_eq_left (by linarith only [e] :
      targetShift j-targetShift i-1 ≤ 0)]
  rw [max_eq_left e,max_eq_right (by linarith only [e] : 0 ≤ targetShift j-targetShift i-1)]
  ring

theorem cheapest_fall (h : 675000001 ≤ i) (p : i ≤ j)
    (a : follow i=targetShift i-1/2)
    (q : ∀ n : ℕ, i ≤ n → n < j → targetShift (n+1) ≤ targetShift n) :
    variation follow j-variation follow i=max 0 (targetShift i-targetShift j-1) := by
  obtain ⟨g,t⟩ := fall_run h p q
  rw [t,g,a]
  rcases le_total (targetShift i-1/2) (targetShift j+1/2) with e|e
  · rw [min_eq_right e,sub_self,max_eq_left (by linarith only [e] :
      targetShift i-targetShift j-1 ≤ 0)]
  rw [min_eq_left e,max_eq_right (by linarith only [e] : 0 ≤ targetShift i-targetShift j-1)]
  ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
