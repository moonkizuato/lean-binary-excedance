module
public import WordBases.FoldFrequencyConditional

/-! Locating the progression containing a given positive rank needs only one integer square root. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def target (r : ℕ) := 3*r+400040001
def coarse (r : ℕ) := Nat.sqrt (target r)
def enough (k r : ℕ) : Prop := target r+3 ≤ k^2+correction k
instance (k r : ℕ) : Decidable (enough k r) := by unfold enough;infer_instance
def label (r : ℕ) := if enough (coarse r) r then coarse r else coarse r+1
def priorCount (k : ℕ) := (k^2+correction k-400040004)/3

theorem priorCount_eq (p : 20001 ≤ k) : priorCount k=total k := by
  have := total_formula p
  unfold priorCount
  omega

theorem enough_iff (p : 20001 ≤ k) : enough k r ↔ r ≤ total k := by
  have := total_formula p
  unfold enough target
  omega

theorem initial : total 20001=0 := by
  rw [total,Ioc_self,sum_empty]

theorem coarse_spec (r : ℕ) :
    20001 ≤ coarse r ∧ (coarse r)^2 ≤ target r ∧ target r < (coarse r+1)^2 := by
  unfold coarse
  refine ⟨?_,le_of_not_gt (fun z => lt_irrefl _ (Nat.sqrt_lt'.mpr z)),Nat.sqrt_lt'.mp (Nat.lt_succ_self _)⟩
  by_contra! h
  have := Nat.sqrt_lt'.mp h
  unfold target at this
  omega

theorem upper_label (r : ℕ) : r ≤ total (coarse r+1) := by
  obtain ⟨p,_,t⟩ := coarse_spec r
  have := total_formula (show 20001 ≤ coarse r+1 by omega)
  unfold target at t
  omega

theorem lower_label (r : ℕ) : total (coarse r-1) < r ∨ coarse r=20001 := by
  obtain ⟨a,b,_⟩ := coarse_spec r
  rcases a.eq_or_lt with e|h
  · exact Or.inr e.symm
  left
  have := total_formula (show 20001 ≤ coarse r-1 by omega)
  have := (periodic (coarse r-1)).1
  have f : (coarse r-1)^2+2*coarse r=(coarse r)^2+1 := by
    have q : coarse r-1+1=coarse r := by omega
    have u := congrArg (fun x => x^2) q
    nlinarith only [q,u]
  unfold target at b
  omega

theorem label_spec (p : 0 < r) :
    20002 ≤ label r ∧ total (label r-1) < r ∧ r ≤ total (label r) := by
  have a := (coarse_spec r).1
  have b := upper_label r
  have t := lower_label r
  have h := initial
  unfold label
  split
  next v =>
    have g := (enough_iff a).mp v
    by_cases z : coarse r=20001
    · rw [z] at g
      omega
    omega
  next v =>
    have g := mt (enough_iff a).mpr v
    rw [Nat.add_sub_cancel]
    omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
