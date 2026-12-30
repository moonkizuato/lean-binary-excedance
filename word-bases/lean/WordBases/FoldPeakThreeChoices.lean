module
public import WordBases.FoldPeakThreshold

/-! At length three a target with a two-cell representation has two whole strips. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

open Moment

theorem one_cell (v : List ℕ) (e : v.length=3) (f : valid 0 0 v) :
    1 ≤ occupied v ∧ (occupied v=1 → v=[3,0,0] ∨ v=[0,3,0] ∨ v=[0,0,3]) := by
  match v with
  | [x,y,w] =>
    simp only [valid] at f
    simp only [occupied,List.cons.injEq,eq_self,and_true]
    split_ifs <;> omega
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at e

theorem rare (h : v.length=3) (g : v≠[3,0,3])
    (f : ∃ p ∈ choices 0 0 0 v, occupied p.1+occupied p.2 < 3) :
    v=[6,0,0] ∨ v=[0,6,0] ∨ v=[0,0,6] ∨ v=[0,3,3] ∨ v=[3,3,0] := by
  obtain ⟨⟨u,t⟩,m,l⟩ := f
  obtain ⟨hu,ht,au,at',r⟩ := (mem_choices ..).mp m
  obtain ⟨p,q⟩ := one_cell u (hu.trans h) au
  obtain ⟨s,d⟩ := one_cell t (ht.trans h) at'
  change occupied u + occupied t < 3 at l
  specialize q (by omega)
  specialize d (by omega)
  subst v
  rcases q with rfl|rfl|rfl <;> rcases d with rfl|rfl|rfl <;> simp_all

theorem at_most_two (z : ℝ) (h : v.length=3) (g : v≠[3,0,3])
    (f : ∃ p ∈ choices 0 0 0 v, occupied p.1+occupied p.2 < 3) :
    Spacing.mass z v ≤ 2*z^2 := by
  rcases rare h g f with rfl|rfl|rfl|rfl|rfl
  all_goals
    rw [mass_flow]
    norm_num [flow_cons,sum_range_succ,flow_nil,exitWeight,fits,inc]
    nlinarith [sq_nonneg z]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
