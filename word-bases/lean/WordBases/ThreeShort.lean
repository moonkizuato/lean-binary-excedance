module
public import WordBases.ThreeCount

/-! The short cases have extra solutions. Four witnesses suffice to
exclude them from the three-set classification. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs Finset
variable {n : ℕ}

private theorem witnesses_four (c : Fin n → ℕ) (hi : ∀ i, c i<n)
    (W : Fin 4 → Fin n → ℕ)
    (d : ∀ j, (Tiles.diagonal 0 (W j)).det^2=1)
    (w : ∀ j i, wt (W j i)=raised 0 c i)
    (small : ∀ j i, W j i<2^(wt (W j i)+1))
    (count : (univ.image (fun j => codes (W j))).card=4) (m : ℕ) :
    4≤(single m c).ncard := by
  apply le_trans _ (zero_le_offset m hi)
  rw [← count,← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (single_finite hi 0)
  intro S h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  refine ⟨⟨W j,d j,w j,rfl⟩,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact small j i

private def monoShort4 : Fin 4 → Fin 4 → ℕ :=
  ![![3,7,13,14],
    ![5,7,11,14],
    ![5,7,13,14],
    ![6,7,11,13]]

set_option maxHeartbeats 9000000 in
theorem mono_short_4 (m : ℕ) : 4≤(single m (monoProfile 1)).ncard := by
  apply witnesses_four _ (fun i => (mono_bounds _ i).2) monoShort4
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero, and_true]
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
      simp only [Matrix.det_succ_row_zero]
      decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def doubleShort4 : Fin 4 → Fin 4 → ℕ :=
  ![![3,5,7,14],
    ![3,6,7,13],
    ![3,6,7,14],
    ![5,6,7,11]]

set_option maxHeartbeats 9000000 in
theorem double_short_4 (m : ℕ) : 4≤(single m (doubleProfile 1)).ncard := by
  apply witnesses_four _ (fun i => (double_bounds _ i).2) doubleShort4
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero, and_true]
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
      simp only [Matrix.det_succ_row_zero]
      decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def monoShort5 : Fin 4 → Fin 5 → ℕ :=
  ![![3,15,23,29,30],
    ![5,15,23,27,30],
    ![6,15,23,27,29],
    ![6,15,23,29,30]]

set_option maxHeartbeats 9000000 in
theorem mono_short_5 (m : ℕ) : 4≤(single m (monoProfile 2)).ncard := by
  apply witnesses_four _ (fun i => (mono_bounds _ i).2) monoShort5
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero, and_true]
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      rw [Matrix.det_succ_row_zero,Fin.sum_univ_five]
      simp only [Matrix.det_succ_row_zero]
      decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def doubleShort5 : Fin 4 → Fin 5 → ℕ :=
  ![![3,5,15,23,30],
    ![3,6,15,23,29],
    ![3,6,23,29,30],
    ![5,6,15,23,27]]

set_option maxHeartbeats 9000000 in
theorem double_short_5 (m : ℕ) : 4≤(single m (doubleProfile 2)).ncard := by
  apply witnesses_four _ (fun i => (double_bounds _ i).2) doubleShort5
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero, and_true]
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      rw [Matrix.det_succ_row_zero,Fin.sum_univ_five]
      simp only [Matrix.det_succ_row_zero]
      decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end WordBases.Pieces.WindowPoly
