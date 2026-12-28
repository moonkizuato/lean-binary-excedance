module

public import Sharp.Equality

/-! Attaining families and the minimum over all principal determinants. -/
@[expose] public section

namespace Sharp
open Finset SequenceProofs SequenceProofs.Mirror Matrix

def ones (m : ℕ) (i : Fin m) := 2^i.val-1

/-- The first m words are empty, 1, 11, ..., with one final row of r ones. -/
def exampleFamily (m r : ℕ) : Fin (m+1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (ones m) (2^r-1)

theorem ones_det (m : ℕ) : (prefixMatrix (ones m)).det = 1 := by
  induction m with
  | zero => exact det_isEmpty
  | succ m ih =>
    let M := prefixMatrix (ones (m+1))
    let a := Fin.last m
    have he : M.submatrix a.succAbove a.succAbove = prefixMatrix (ones m) := by
      ext i j
      simp only [M, a, submatrix_apply, Fin.succAbove_last_apply]
      rfl
    have ht : M a a = 1 := by
      change (S m m : ℤ) = 1
      rw [S_top, Nat.cast_one]
    change M.det = 1
    rw [det_succ_column M a, sum_eq_single_of_mem a (mem_univ _)]
    · rw [he, ih, ht, pow_add, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, one_mul]
    · intro i _ hi
      have hl : (i:ℕ) < m := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => hi (Fin.ext e))
      have hz : M i a = 0 := by
        change (row (2^i.val-1) m : ℤ) = 0
        rw [row_vanish (by rwa [wt_mersenne] : wt (2^i.val-1) < m), Nat.cast_zero]
      rw [hz,mul_zero,zero_mul]

theorem family_low (m r : ℕ) : removeAt (exampleFamily m r) (Fin.last m) = ones m := by
  funext i
  simp [exampleFamily,removeAt,Fin.succAbove_last_apply]

theorem family_top (m r : ℕ) : exampleFamily m r (Fin.last m) = 2^r-1 := by
  simp [exampleFamily]

theorem family_rest {m r : ℕ} (i : Fin (m+1)) (h : i ≠ Fin.last m) :
    wt (exampleFamily m r i) < m := by
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr h
  change wt (removeAt (exampleFamily m r) (Fin.last m) a) < m
  rw [family_low, ones, wt_mersenne]
  exact a.isLt

theorem family_weight {m r : ℕ} (h : m ≤ r) : MaxWeight (exampleFamily m r) r := by
  have ht : wt (exampleFamily m r (Fin.last m)) = r := by rw [family_top, wt_mersenne]
  refine ⟨fun i => ?_,Fin.last m,ht⟩
  by_cases hi : i = Fin.last m
  · rw [hi,ht]
  exact (family_rest _ hi).le.trans h

theorem family_value {m r : ℕ} (h : m ≤ r) :
    G (exampleFamily m r) = (minimum (m+1) r : ℤ) := by
  rw [one_high h (family_top m r) family_rest, family_low, ones_det, one_pow, mul_one]

/-- For every order k+2 and maximum Hamming weight r ≥ k+1 the displayed
integer is the actual least positive determinant. The definition of G uses
only counts of permutations with specified strict excedance sets. -/
theorem least_positive (k r : ℕ) (hr : k+1 ≤ r) :
    IsLeast {z : ℤ | 0 < z ∧ ∃ X : Fin (k+2) → ℕ, MaxWeight X r ∧ G X = z}
      (minimum (k+2) r : ℤ) := by
  constructor
  · exact ⟨Int.natCast_pos.mpr (minimum_pos (by omega)), exampleFamily (k+1) r,
      family_weight hr, family_value hr⟩
  · rintro z ⟨hz,X,hw,rfl⟩
    exact sharp_bound hw hz

/-- A version with the order given directly and the sum written explicitly. -/
theorem factorial_tail (n r : ℕ) (hn : 2 ≤ n) (hr : n-1 ≤ r) :
    IsLeast {z : ℤ | 0 < z ∧ ∃ X : Fin n → ℕ, MaxWeight X r ∧ G X = z}
      (((∏ i ∈ range (n-1), i.factorial * (i+1).factorial) *
      ∑ i ∈ Ico (n-1) (r+1), i.factorial * (i+1).factorial *
        Nat.stirlingSecond (r+1) (i+1)^2 : ℕ) : ℤ) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  simpa only [minimum,D,tail,B,scale,stirling] using least_positive k r (by omega)

end Sharp
