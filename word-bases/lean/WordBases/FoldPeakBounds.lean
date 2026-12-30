module
public import WordBases.FoldPeakExchange

/-! Simultaneous estimates for active and forced suffixes. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

def Shape (z : ℝ) (v : List ℕ) :=
  v=List.replicate v.length 2 ∨ (P z=0 ∧ v=[3,0,3])

structure Here (z : ℝ) (i a b : ℕ) (v : List ℕ) : Prop where
  weak : flow z i a b v ≤ A z v.length
  lag : a < i → b=i → 2 ≤ v.length → Saving z v.length (flow z i a b v)
  aligned : a=i → b=i → flow z i a b v=A z v.length → Shape z v

def Ready (z : ℝ) (v : List ℕ) :=
  ∀ i a b, a ≤ b → b ≤ i → Here z i a b v

structure Bound (z : ℝ) (v : List ℕ) : Prop where
  ready : Ready z v
  stay : ∀ i a b, flow z i a b v ≤ cap z v.length (max a b-i)
  extra : ∀ i a b, i ≤ max a b → a≠b →
    flow z i a b v ≤ z*cap z v.length (max a b-i)

theorem Ready.le (h : Ready z v) (ha : a ≤ i) (hb : b ≤ i) :
    flow z i a b v ≤ A z v.length := by
  rcases le_total a b with e|e
  · exact (h i a b e hb).weak
  rw [flip z i b]
  exact (h i b a e ha).weak

theorem Ready.save (h : Ready z v) (e : max a b = i) (ne : a≠b) (l : 2 ≤ v.length) :
    Saving z v.length (flow z i a b v) := by
  rcases lt_or_gt_of_ne ne with p|p
  · exact (h i a b p.le (by omega)).lag (by omega) (by omega) l
  rw [flip z i b]
  exact (h i b a p.le (by omega)).lag (by omega) (by omega) l

theorem Ready.light (hz : Zone z) (h : Ready z v) (e : max a b = i) (ne : a≠b) :
    flow z i a b v ≤ z*D z v.length := by
  by_cases l : 2 ≤ v.length
  · rw [D_eq z l]
    exact (h.save e ne l).1
  have p := hz.pos
  match v with
  | [] =>
    rw [flow_nil,ite_eq_right (by omega),List.length_nil,D_zero]
    positivity
  | [w] =>
    refine (h.le (by omega) (by omega)).trans ?_
    change A z 1 ≤ z*D z 1
    rw [A,D_one]
    nlinarith [hz.upper]
  | _::_::_ => simp at l

theorem Ready.bound (hz : Zone z) (h : Ready z v)
    (f : ∀ i a b, i < max a b →
      flow z i a b v ≤ cap z v.length (max a b-i) ∧
      (a≠b → flow z i a b v ≤ z*cap z v.length (max a b-i))) :
    Bound z v := by
  refine ⟨h,?_,?_⟩
  · intro i a b
    rcases le_or_gt (max a b) i with e|e
    · rw [Nat.sub_eq_zero_of_le e,cap_zero]
      exact (h.le (by omega) (by omega)).trans (hz.major _)
    exact (f i a b e).1
  intro i a b e ne
  rcases eq_or_lt_of_le e with p|p
  · rw [Nat.sub_eq_zero_of_le p.ge,cap_zero]
    exact h.light hz p.symm ne
  exact (f i a b p).2 ne

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
