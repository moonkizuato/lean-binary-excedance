module
public import WordBases.FoldAdvanceApproximation
public import WordBases.FoldAdvanceError

/-! Two overlapping families of cells realize the full closed interval of limit values of the discrepancy. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

def Recurrent (x : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 675000001 ≤ n ∧ |discrepancy n-x| < u

theorem recurrent (a : -26 ≤ x) (b : x ≤ 80) : Recurrent x := by
  intro u hu B
  obtain ⟨k,v⟩ := exists_nat_gt (1054/u)
  have f : ∃ m : ℕ, 67500 ≤ m ∧ B ≤ m ∧ k ≤ m ∧ residual3 (m+1) ≤ x ∧ x ≤ residual3 (m+1)+62 := by
    rcases le_or_gt x 36 with h|h
    · let m := 27*(B+k+2500)+9
      have t : 67500 ≤ m := by unfold m;omega
      refine ⟨m,t,by unfold m;omega,by unfold m;omega,?_⟩
      rw [lower_residue t (by unfold m;omega)]
      exact ⟨a,by linarith only [h]⟩
    let m := 27*(B+k+2500)+17
    have t : 67500 ≤ m := by unfold m;omega
    refine ⟨m,t,by unfold m;omega,by unfold m;omega,?_⟩
    rw [upper_residue t (by unfold m;omega)]
    exact ⟨by linarith only [h],by linarith only [b]⟩
  obtain ⟨m,d,y,z,l,t⟩ := f
  obtain ⟨n,p,q,w⟩ := within_cell d l t
  have g := (div_lt_iff₀ hu).mp (v.trans_le (Nat.cast_le.mpr z))
  refine ⟨n,y.trans p,q,?_⟩
  exact lt_of_mul_lt_mul_left (w.trans_lt g) (Nat.cast_nonneg _)

theorem limit_set (x : ℝ) : Recurrent x ↔ -26 ≤ x ∧ x ≤ 80 := by
  refine ⟨fun r => ?_,fun a => recurrent a.1 a.2⟩
  constructor
  · by_contra! bad
    obtain ⟨n,_,t,h⟩ := r (-26-x) (by linarith only [bad]) 0
    linarith only [(count_error t).1,(abs_lt.mp h).2]
  by_contra! bad
  obtain ⟨n,_,t,h⟩ := r (x-80) (by linarith only [bad]) 0
  linarith only [(count_error t).2,(abs_lt.mp h).1]

theorem count_estimate (e : 675000001 ≤ n) :
    |(count3 n:ℝ)+155000-62/27*forecast n 2| < 3 := by
  obtain ⟨a,b⟩ := count_error e
  unfold discrepancy at a b
  rw [abs_lt]
  constructor <;> linarith only [a,b]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
