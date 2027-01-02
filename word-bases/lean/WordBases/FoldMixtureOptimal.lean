module
public import WordBases.FoldMixtureOuter

/-! Sharp concentration in an interval of length 27. All optimal left endpoints form the closed interval from 12 to 15. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}

theorem middle_total : (∑ _i ∈ middle, (27:ℝ)) = 675 := by
  have a : #middle = 25 := by decide
  rw [sum_const,a,nsmul_eq_mul]
  norm_num

theorem middle_upper (x : ℝ) :
    (∑ i ∈ middle, spanMass (edge i) x) ≤ 675 := by
  rw [← middle_total]
  exact sum_le_sum fun _ _ => span_upper _ _

theorem middle_equal (a : 12 ≤ x) (b : x ≤ 15) :
    (∑ i ∈ middle, spanMass (edge i) x) = 675 := by
  rw [← middle_total]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h,l,r⟩ := mem_middle.mp hi
  obtain ⟨u,v⟩ := middle_edges h l r
  exact span_full (v.trans a) (by linarith only [u,b])

theorem middle_strict (h : x < 12 ∨ 15 < x) :
    (∑ i ∈ middle, spanMass (edge i) x) < 675 := by
  rw [← middle_total]
  refine sum_lt_sum (fun _ _ => span_upper _ _) ?_
  rcases h with l|r
  · refine ⟨11,by decide,?_⟩
    rw [outside_edges.2.2.1]
    exact span_left l
  refine ⟨15,by decide,?_⟩
  rw [outside_edges.2.2.2]
  exact span_right (by linarith only [r])

theorem optimal_bound (x : ℝ) : window x ≤ 40/93 := by
  linarith only [split_window x,middle_upper x,pair_upper x]

theorem optimal_endpoints (x : ℝ) : window x = 40/93 ↔ 12 ≤ x ∧ x ≤ 15 := by
  constructor
  · intro g
    by_contra! b
    have d : x < 12 ∨ 15 < x := by
      rcases lt_or_ge x 12 with p|p
      · exact Or.inl p
      exact Or.inr (b p)
    linarith only [split_window x,middle_strict d,pair_upper x,g]
  rintro ⟨a,b⟩
  linarith only [split_window x,middle_equal a b,pair_equal a b]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
