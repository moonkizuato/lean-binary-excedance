module
public import WordBases.FoldShiftedLinks

/-! An interior one-row move must spend at least one missing slot at one of its neighboring links. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

abbrev valid (s i : ℕ) := {p ∈ antidiagonal s | ready i p}

def oneRow (i : ℕ) (p q : State) : ℝ := if edge i p q then 1 else 0

theorem oneRow_nn (i : ℕ) (p q : State) : 0 ≤ oneRow i p q := by
  unfold oneRow
  split <;> norm_num

theorem in_two {D : Finset State} (sub : D ⊆ antidiagonal s) (i : ℕ) (q : State) :
    ∑ p ∈ D, oneRow i p q ≤ 2 := by
  have h : #{p ∈ D | edge i p q} ≤ 2 := by
    refine le_trans (card_le_card (filter_subset_filter _ sub)) ((singles_in ..).trans ?_)
    split <;> decide
  simp only [oneRow,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h

theorem out_two {D : Finset State} (sub : D ⊆ antidiagonal s) (i : ℕ) (p : State) :
    ∑ q ∈ D, oneRow i p q ≤ 2 := by
  have h : #{q ∈ D | edge i p q} ≤ 2 := by
    refine le_trans (card_le_card (filter_subset_filter _ sub)) ((singles_out ..).trans ?_)
    split <;> decide
  simp only [oneRow,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h

theorem edge_cost (a : 0 < #(core s j i)) (b : 0 < #(core t i k)) :
    ∑ p ∈ SparseEnds.cut s j, ∑ q ∈ valid t k, oneRow i p q ≤
      4*((loss s j i:ℝ)+loss t i k) := by
  let L := {p ∈ SparseEnds.cut s j | ¬ready i p}
  let R := {q ∈ valid t k | ¬past i q}
  have ll : (#L:ℝ) ≤ 2*(loss s j i:ℝ) := by exact_mod_cast (exceptions a).1
  have rr : (#R:ℝ) ≤ 2*(loss t i k:ℝ) := by
    have eq : R={p ∈ antidiagonal t | ready k p ∧ ¬past i p} := by
      ext p
      simp only [R,valid,mem_filter,and_assoc]
    rw [eq]
    exact_mod_cast (exceptions b).2
  have c : ∑ p ∈ L, ∑ q ∈ valid t k, oneRow i p q ≤ (#L:ℝ)*2 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun p _ => out_two (filter_subset ..) i p)
  have d : ∑ p ∈ SparseEnds.cut s j, ∑ q ∈ R, oneRow i p q ≤ (#R:ℝ)*2 := by
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun q _ => in_two (filter_subset ..) i q)
  have u := add_le_add c d
  unfold L R at u
  rw [sum_filter] at u
  have cr (p : State) :
      ∑ q ∈ {q ∈ valid t k | ¬past i q}, oneRow i p q =
        ∑ q ∈ valid t k, if ¬past i q then oneRow i p q else 0 := sum_filter ..
  simp only [cr,← sum_add_distrib] at u
  refine le_trans ?_ (u.trans (by linarith only [ll,rr]))
  refine sum_le_sum (fun p _ => ?_)
  by_cases e : ready i p
  · rw [ite_eq_right (not_not.mpr e),zero_add]
    refine sum_le_sum (fun q _ => ?_)
    by_cases f : edge i p q
    · rw [ite_eq_left ((toggle f).mp e)]
    simp [oneRow,f]
  rw [ite_eq_left e]
  exact le_add_of_nonneg_right (sum_nonneg (fun q _ => ite_nonneg (oneRow_nn ..) le_rfl))

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
