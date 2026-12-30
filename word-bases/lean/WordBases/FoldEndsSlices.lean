module
public import WordBases.FoldEndsFirstThree

/-! Counting incoming steps from the whole diagonal and from the states beyond an earlier mark. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

abbrev cut (s j : ℕ) := {p ∈ antidiagonal s | past j p}

def volume (z : ℝ) (i : ℕ) (v : List ℕ) (D : Finset State) :=
  ∑ p ∈ D, flow z i p.1 p.2 v

theorem whole_count (s i : ℕ) :
    #{p ∈ antidiagonal s | ready i p} ≤ i+1 := by
  conv_rhs => rw [← card_range (i+1)]
  refine card_le_card_of_injOn (fun p => p.1) ?_ ?_
  · intro p hp
    simp only [mem_coe,mem_filter,mem_range,ready] at hp ⊢
    omega
  intro p hp q hq he
  simp only [mem_coe,mem_filter,mem_antidiagonal] at hp hq
  dsimp at he
  exact Prod.ext he (by omega)

theorem cut_count (s i j : ℕ) :
    #{p ∈ cut s j | ready i p} ≤ i-j := by
  conv_rhs => rw [← card_range (i-j)]
  refine card_le_card_of_injOn (fun p => i-p.1) ?_ ?_
  · intro p hp
    simp only [mem_coe,cut,mem_filter,past,ready,mem_range] at hp ⊢
    omega
  intro p hp q hq he
  simp only [mem_coe,cut,mem_filter,ready,mem_antidiagonal] at hp hq
  dsimp at he
  exact Prod.ext (by omega) (by omega)

theorem entry_sum (hz : 0 < z) {D : Finset State} (sub : D ⊆ antidiagonal s)
    (e : #{p ∈ D | ready i p} ≤ k) (r : State) :
    (∑ p ∈ D, move z i p r) ≤
      (if past i r then (k:ℝ)*z^2 else 0)+2*z := by
  simp only [move,sum_add_distrib]
  refine add_le_add ?_ ?_
  · by_cases h : past i r
    · have f (p : State) : (ready i p ∧ past i r) ↔ ready i p := and_iff_left h
      simp only [f,ite_eq_left h]
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (sq_nonneg z)
    simp only [h,and_false,ite_false,sum_const_zero,le_refl]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have f : #{p ∈ D | edge i p r} ≤ 2 := by
    refine le_trans (card_le_card (filter_subset_filter _ sub)) ((singles_in r i s).trans ?_)
    split <;> decide
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast f) hz.le

theorem volume_step (hz : 0 < z) (hw : 0 < w) {D : Finset State} (sub : D ⊆ antidiagonal s)
    (e : #{p ∈ D | ready i p} ≤ k) (v : List ℕ) :
    volume z i (w::v) D ≤ (k:ℝ)*z^2 * volume z (i+1) v (cut (s+w) i) +
      2*z * volume z (i+1) v (antidiagonal (s+w)) := by
  have u (p : State) (hp : p ∈ D) : flow z i p.1 p.2 (w::v) =
      ∑ r ∈ antidiagonal (s+w), move z i p r * flow z (i+1) r.1 r.2 v := by
    rw [flow_transfer z _ _ _ _ hw,mem_antidiagonal.mp (sub hp)]
  rw [volume,sum_congr rfl u,sum_comm,volume,cut,sum_filter,volume,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun r _ => ?_)
  rw [← sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (entry_sum hz sub e r) (flow_nn hz.le ..))
  split <;> simp [add_mul]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
