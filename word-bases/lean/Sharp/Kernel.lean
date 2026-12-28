module

public import Sharp.Forced

/-! The kernel is defined by actual permutation counts, not the row model. -/
@[expose] public section

namespace Sharp
open Finset SequenceProofs SequenceProofs.Mirror Matrix

variable {k r : ℕ}

def rows (X : Fin k → ℕ) : Family k := fun a i => row (X a) i

def kernel (X : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun a b => (a329369 (splice (X a) (X b)) : ℤ)

def G (X : Fin k → ℕ) : ℤ := (kernel X).det

def MaxWeight (X : Fin k → ℕ) (r : ℕ) :=
  (∀ a, wt (X a) ≤ r) ∧ ∃ a, wt (X a) = r

variable {X : Fin k → ℕ}

theorem gram_kernel (h : ∀ a, wt (X a) ≤ r) : kernel X = gram (rows X) (range (r+1)) := by
  ext a b
  rw [kernel, Matrix.of_apply, splice_eq (X a) (X b) (le_max_right r (X b).size), pairing]
  have hsub : range (r+1) ⊆ range (max r (X b).size+1) :=
    range_mono (Nat.succ_le_succ (le_max_left _ _))
  have he : ∑ i ∈ range (r+1), scale i * row (X a) i * row (X b) i =
      ∑ i ∈ range (max r (X b).size+1), scale i * row (X a) i * row (X b) i := by
    apply sum_subset hsub
    intro i _ hi
    rw [mem_range_succ_iff] at hi
    rw [row_vanish ((h a).trans_lt (lt_of_not_ge hi)), mul_zero, zero_mul]
  rw [← he, Nat.cast_sum, gram, Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  unfold rows
  push_cast
  ring

theorem G_eq (h : ∀ a, wt (X a) ≤ r) : G X = mass (rows X) (range (r+1)) := by
  rw [G, gram_kernel h, mass]

theorem G_nonneg (X : Fin k → ℕ) : 0 ≤ G X := by
  rw [G_eq (r:=univ.sup (fun a => wt (X a))) (fun a => le_sup (f:=fun i => wt (X i)) (mem_univ a))]
  exact mass_nonneg _ _

theorem G_divisible (X : Fin k → ℕ) : (D k : ℤ) ∣ G X := by
  rw [G_eq (r:=univ.sup (fun a => wt (X a))) (fun a => le_sup (f:=fun i => wt (X i)) (mem_univ a))]
  exact divisor _ _

theorem G_zero (h : ∀ a, wt (X a) ≤ r) (hr : r+1 < k) : G X = 0 := by
  rw [G_eq h, binet]
  apply sum_eq_zero
  intro s hs
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
  have hi := card_le_card hsub
  rw [hc, card_range] at hi
  exact False.elim (hr.not_ge hi)

theorem top_pos {a : Fin k} (h : wt (X a) = r) : 0 < rows X a r :=
  Int.natCast_pos.mpr ((RowShape.row_pos_iff _ _).mpr h.ge)

theorem normalized {a : Fin k} (h : wt (X a) = r) (i : ℕ) :
    rows X a r * S r i ≤ rows X a i := by
  subst r
  unfold rows
  exact_mod_cast (envelope (X a) i).1

theorem normalized_strict {a : Fin k} (h : wt (X a) = r)
    (hn : X a ≠ 2^r-1) {i : ℕ} (hi : i < r) :
    rows X a r * S r i < rows X a i := by
  subst r
  unfold rows
  exact_mod_cast (envelope (X a) i).2 hn hi

theorem rows_injective (h : 0 < G X) : Function.Injective X := by
  intro a b he
  by_contra hn
  apply h.ne'
  unfold G
  apply det_zero_of_row_eq hn
  funext c
  simp [kernel, he]

end Sharp
