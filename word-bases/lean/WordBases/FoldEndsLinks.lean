module
public import WordBases.FoldEndsMiddle

/-! A one-sided middle jump has at most one successor and at most two predecessors. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

abbrev arrow (i j : ℕ) (p r : State) := ¬ready i p ∧ link i j p r

theorem arrow_out {p r : State} (h : arrow i j p r) : outside i p := by
  refine ⟨h.1,?_⟩
  rcases h.2 with t|t <;> omega

theorem arrow_next (i j b : ℕ) (p : State) :
    #{r ∈ antidiagonal b | arrow i j p r} ≤ 1 := by
  refine card_le_one.mpr ?_
  intro r hr s hs
  simp only [mem_filter,mem_antidiagonal,arrow,ready,link] at hr hs
  exact Prod.ext (by omega) (by omega)

theorem arrow_prev (i j a : ℕ) (r : State) :
    #{p ∈ antidiagonal a | arrow i j p r} ≤ 2 := by
  conv_rhs => rw [← card_range 2]
  refine card_le_card_of_injOn (fun p => if p.1+r.1=i+1+j then 0 else 1) ?_ ?_
  · intro p _
    simp only [mem_coe,mem_range]
    split <;> omega
  intro p hp q hq he
  simp only [mem_coe,mem_filter,mem_antidiagonal,arrow,link] at hp hq
  dsimp only at he
  split_ifs at he <;> exact Prod.ext (by omega) (by omega)

theorem count_outer (a : ℕ) :
    #{p ∈ antidiagonal a | outerPoint p} ≤ 2 := by
  refine (card_le_card (t:={(0,a),(a,0)}) ?_).trans ?_
  · intro p hp
    simp only [mem_filter,mem_antidiagonal,outerPoint,mem_insert,mem_singleton] at hp ⊢
    rcases hp.2 with r|r
    · exact Or.inl (Prod.ext r (by dsimp;omega))
    exact Or.inr (Prod.ext (by dsimp;omega) r)
  exact le_trans (card_insert_le ..) (by simp)

theorem tail_arrow (hz : 0 < z) (i j a b : ℕ) :
    (∑ p ∈ antidiagonal a, ∑ r ∈ antidiagonal b,
      if arrow i j p r then border z 0 p else 0) ≤ fringe z i a := by
  refine sum_le_sum (fun p _ => ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  by_cases h : outside i p
  · rw [ite_eq_left h]
    exact mul_le_of_le_one_left (border_nn hz ..) (by exact_mod_cast arrow_next i j b p)
  have f : {r ∈ antidiagonal b | arrow i j p r} = ∅ :=
    filter_eq_empty_iff.mpr (fun _ _ e => h (arrow_out e))
  simp [f,h]


theorem left_outer (z : ℝ) (i j a b : ℕ) :
    (∑ p ∈ antidiagonal a, ∑ r ∈ antidiagonal b,
      if outerPoint p then (if arrow i j p r then z^2 else 0) else 0) ≤ 2*z^2 := by
  simp only [sum_ite_irrel,sum_const_zero]
  rw [← sum_filter]
  calc
    _ ≤ ∑ _p ∈ antidiagonal a with outerPoint _p, z^2 := by
      refine sum_le_sum (fun p _ => ?_)
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left (sq_nonneg z) (by exact_mod_cast arrow_next i j b p)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_outer a) (sq_nonneg z)

theorem right_outer (hz : 0 < z) (i j a b : ℕ) :
    (∑ p ∈ antidiagonal a, ∑ r ∈ antidiagonal b,
      if outerPoint r then (if arrow i j p r then z^3 else 0) else 0) ≤ 4*z^3 := by
  rw [sum_comm]
  simp only [sum_ite_irrel,sum_const_zero]
  rw [← sum_filter]
  calc
    _ ≤ ∑ _r ∈ antidiagonal b with outerPoint _r, 2*z^3 := by
      refine sum_le_sum (fun r _ => ?_)
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast arrow_prev i j a r) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      have h : (#{r ∈ antidiagonal b | outerPoint r} : ℝ) ≤ 2 := by exact_mod_cast count_outer b
      exact mul_le_mul_of_nonneg_right (by linarith : _ ≤ (4:ℝ)) (by positivity)

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
