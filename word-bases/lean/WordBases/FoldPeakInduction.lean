module
public import WordBases.FoldPeakAligned
public import WordBases.FoldPeakLagTwo

/-! All suffixes in the critical interval, including the equality statement. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem long_step (hz : Zone z) (w : ℕ) (h : Bound z (x::v)) (j : Bound z v)
    (hv : 2 ≤ v.length) : Bound z (w::x::v) := by
  apply extend hz h
  intro i a b hab hb
  have e : 3 ≤ (x::v).length := by simp;omega
  refine ⟨(general h hz (hab.trans hb) hb w e).1,?_,?_⟩
  · intro p q _
    subst b
    obtain ⟨r,f⟩ := lag_cases h j hz p w
    exact (hz.row_saving (show 4 ≤ v.length+2 by omega) r).down hz.pos f
  intro p q eq
  subst a b
  exact Or.inl (aligned h hz e eq)

theorem all_suffixes (hz : Zone z) (v : List ℕ) : Bound z v := by
  match v with
  | [] => exact empty hz
  | [w] => exact single hz _
  | [w,x] => exact pair hz _ _
  | [w,x,y] => exact triple hz _ _ _
  | w::x::y::u::v =>
    exact long_step hz w (all_suffixes hz (x::y::u::v)) (all_suffixes hz (y::u::v)) (by simp)
termination_by v.length

theorem Zone.maximum (hz : Zone z) (v : List ℕ) :
    Spacing.mass z v ≤ A z v.length := by
  rw [mass_flow]
  exact (all_suffixes hz v).ready.le le_rfl le_rfl

theorem Zone.equality (hz : Zone z) (v : List ℕ) :
    Spacing.mass z v = A z v.length ↔ Shape z v := by
  constructor
  · rw [mass_flow]
    exact ((all_suffixes hz v).ready 0 0 0 le_rfl le_rfl).aligned rfl rfl
  rintro (u|⟨e,rfl⟩)
  · exact (congrArg (Spacing.mass z) u).trans (value z _)
  have q := gap_three z
  rw [e,mul_zero] at q
  exact (sub_eq_zero.mp q).symm

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
