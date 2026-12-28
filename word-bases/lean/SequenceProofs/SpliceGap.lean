module

public import SequenceProofs.RowRecovery

/-!
# A sum of squares and strict separation of distinct words

The determinant of the 2 by 2 matrix of spliced counts is an integer
sum of squares. The input words can have unrelated lengths.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Mirror

open Tags

def minorTerm (v u : ℕ → ℕ) (i j : ℕ) : ℤ :=
  (scale i : ℤ) * scale j * ((v i : ℤ) * u j - (v j : ℤ) * u i)^2

theorem minor_nonneg (v u : ℕ → ℕ) (i j : ℕ) : 0 ≤ minorTerm v u i j :=
  mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (sq_nonneg _)

theorem last_slice (v u : ℕ → ℕ) (b j : ℕ) :
    ∑ i ∈ range (b+1), minorTerm v u i j =
      (scale j : ℤ) * ((u j : ℤ)^2 * pairing b v v + (v j : ℤ)^2 * pairing b u u -
        2 * v j * u j * pairing b v u) := by
  simp only [pairing, Nat.cast_sum, Nat.cast_mul, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  unfold minorTerm
  ring

theorem pairing_next (b : ℕ) (v u : ℕ → ℕ) :
    pairing (b+1) v u = pairing b v u + scale (b+1)*v (b+1)*u (b+1) :=
  sum_range_succ _ _

theorem lagrange (v u : ℕ → ℕ) (b : ℕ) :
    (pairing b v v : ℤ) * pairing b u u - (pairing b v u : ℤ)^2 =
      ∑ j ∈ range (b+1), ∑ i ∈ range j, minorTerm v u i j := by
  induction b with
  | zero =>
    simp [pairing]
    ring
  | succ b ih =>
    rw [sum_range_succ, ← ih, last_slice, pairing_next, pairing_next, pairing_next]
    push_cast
    ring

def gapDet (x y : ℕ) : ℤ :=
  (a329369 (splice x x) : ℤ) * a329369 (splice y y) - (a329369 (splice x y) : ℤ)^2

theorem splice_squares {x y b : ℕ} (hx : x.size ≤ b) (hy : y.size ≤ b) :
    gapDet x y = ∑ j ∈ range (b+1), ∑ i ∈ range j, minorTerm (row x) (row y) i j := by
  rw [gapDet, splice_eq x x hx, splice_eq y y hy, splice_eq x y hy, lagrange]

theorem minor_bound {x y i j : ℕ} (hij : i < j) :
    minorTerm (row x) (row y) i j ≤ gapDet x y := by
  let b := max j (max x.size y.size)
  have hx : x.size ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hy : y.size ≤ b := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [splice_squares hx hy]
  exact le_trans (single_le_sum (fun k _ => minor_nonneg _ _ k j) (mem_range.mpr hij))
    (single_le_sum (fun k _ => sum_nonneg fun l _ => minor_nonneg _ _ l k)
      (mem_range_succ_iff.mpr (show j ≤ b from le_max_left _ _)))

theorem scale_ge_two {j : ℕ} (hj : 0 < j) : 2 ≤ scale j := by
  cases j with
  | zero => omega
  | succ j =>
    rw [scale_step]
    have h₁ := Nat.mul_pos (Nat.succ_pos j) (scale_pos j)
    rw [mul_right_comm]
    exact le_trans (Nat.le_add_left 2 j) (Nat.le_mul_of_pos_left _ h₁)

/-- Every nonzero minor gives a quantitative lower bound. -/
theorem weighted_bound {x y i j : ℕ} (hij : i < j)
    (hne : row x i * row y j ≠ row x j * row y i) :
    (scale i : ℤ) * scale j ≤ gapDet x y := by
  have ne : (row x i : ℤ)*row y j ≠ (row x j : ℤ)*row y i := by exact_mod_cast hne
  have hs : 1 ≤ ((row x i : ℤ)*row y j - (row x j : ℤ)*row y i)^2 :=
    Int.add_one_le_iff.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  apply le_trans _ (minor_bound (x:=x) (y:=y) hij)
  unfold minorTerm
  exact le_mul_of_one_le_right (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) hs

theorem separating_column {x y : ℕ} (h : x ≠ y) :
    ∃ j, 0 < j ∧ row x 0 * row y j ≠ row x j * row y 0 := by
  by_contra hn
  apply h
  apply recover (b := row x 0) (first_pos y)
  intro j
  by_cases hj : j = 0
  · subst j; ring
  · have eq : row x 0 * row y j = row x j * row y 0 :=
      by_contra fun ne => hn ⟨j, Nat.pos_of_ne_zero hj, ne⟩
    rw [eq, mul_comm]

/-- A gap of at least two for *all* distinct binary words. -/
theorem splice_strict {x y : ℕ} (h : x ≠ y) :
    a329369 (splice x y)^2 + 2 ≤ a329369 (splice x x) * a329369 (splice y y) := by
  obtain ⟨j, hj, ne⟩ := separating_column h
  have hs := weighted_bound hj ne
  rw [scale_zero, Nat.cast_one, one_mul, gapDet] at hs
  have bound : (2:ℤ) ≤ scale j := by exact_mod_cast scale_ge_two hj
  have result := le_sub_iff_add_le.mp (bound.trans hs)
  rw [add_comm] at result
  exact_mod_cast result

theorem splice_eq_iff (x y : ℕ) :
    a329369 (splice x y)^2 = a329369 (splice x x) * a329369 (splice y y) ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    have := splice_strict hne
    omega
  · rintro rfl; rw [pow_two]

end Mirror
end SequenceProofs
