module

public import SequenceProofs.PrefixShape

/-!
# Sharp log-concavity of the nonzero coefficients of A329369 (10)

Write g for the number of zeros immediately after the first one.
The first g+1 coefficients form a geometric progression of ratio 2.
Every log-concavity inequality centered at a positive column j ≥ g
is strict, up to and including the final nonzero column.
-/

@[expose] public section

namespace SequenceProofs
namespace Tags

private theorem shifted_tail {n i : ℕ} (hn : 0 < n) (hc : LogConcaveRow (low n))
    (hi : i+1 ≤ z n) (hg : gap n ≤ i+1) :
    (mass (low n) (i-gap n) : ℚ) * mass (low n) (i+2-gap n) <
      (mass (low n) (i+1-gap n) : ℚ)^2 := by
  rw [z_decompose hn] at hi
  rcases lt_or_eq_of_le hg with h|h
  · rw [Nat.sub_add_comm (m:=2) (by omega : gap n ≤ i),
        Nat.sub_add_comm (m:=1) (by omega : gap n ≤ i)]
    exact tail_strict hc (by omega)
  · rw [h, Nat.sub_eq_zero_of_le (Nat.le_succ _), Nat.sub_self,
      show i+2-(i+1) = 1 by omega, pow_two]
    exact mul_lt_mul_of_pos_left (mass_descends (Nat.zero_le _)) (mass_pos (Nat.zero_le _))

private theorem strict_step {n i : ℕ} (hn : 0 < n) (hc : LogConcaveRow (low n))
    (hi : i+1 ≤ z n) (hg : gap n ≤ i+1) :
    c n i * c n (i+2) < c n (i+1)^2 := by
  have h := shifted_tail hn hc hi hg
  have hw : i+1 < n.size := by
    have := wt_pos hn
    unfold z at hi
    omega
  rw [c_mass hn i, c_mass hn (i+2), c_mass hn (i+1), mul_pow]
  calc
    _ = (prefixFactor n i * prefixFactor n (i+2)) *
        ((mass (low n) (i-gap n) : ℚ) * mass (low n) (i+2-gap n)) := by ring
    _ < (prefixFactor n i * prefixFactor n (i+2)) *
        (mass (low n) (i+1-gap n) : ℚ)^2 :=
      mul_lt_mul_of_pos_left h (mul_pos (prefix_pos hn _) (prefix_pos hn _))
    _ ≤ _ := mul_le_mul_of_nonneg_right (prefix_log_concave hw) (sq_nonneg _)

private theorem geometric_step {n i : ℕ} (hn : 0 < n) (hg : i+1 < gap n) :
    c n i * c n (i+2) = c n (i+1)^2 := by
  rw [initial_doubling hn hg, initial_doubling hn (by omega : i < gap n)]
  ring

theorem c_log_concave (n : ℕ) : LogConcaveRow n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i
    by_cases hi : i+1 ≤ z n
    · have hn : 0 < n := by
        by_contra! h
        have he : n = 0 := by omega
        rw [he, z_zero] at hi
        omega
      rcases lt_or_ge (i+1) (gap n) with hg|hg
      · exact (geometric_step hn hg).le
      · exact (strict_step hn (ih _ (low_smaller hn.ne')) hi hg).le
    · rw [c_vanish (by omega : z n < i+2), mul_zero]
      exact sq_nonneg _

theorem c_strict_iff {n i : ℕ} (hi : i+1 ≤ z n) :
    c n i * c n (i+2) < c n (i+1)^2 ↔ gap n ≤ i+1 := by
  have hn : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega, z_zero] at hi
    omega
  exact ⟨fun h => le_of_not_gt fun hg => h.ne (geometric_step hn hg),
    strict_step hn (c_log_concave _) hi⟩

theorem c_equality_iff {n i : ℕ} (hi : i+1 ≤ z n) :
    c n i * c n (i+2) = c n (i+1)^2 ↔ i+1 < gap n := by
  rw [← not_le, ← c_strict_iff hi]
  exact ⟨fun e h => h.ne e, fun h => le_antisymm (c_log_concave n i) (le_of_not_gt h)⟩

theorem c_initial {n k : ℕ} (hn : 0 < n) (hk : k ≤ gap n) :
    c n k = 2^k * a329369 (low n) := by
  induction k with
  | zero => simp [c_mass hn, prefixFactor, mass_start]
  | succ k ih =>
    rw [initial_doubling hn hk, ih (Nat.le_of_succ_le hk), pow_succ]
    ring

/-- This is a statement about the extracted coefficients, not about
inserting artificial zero terms between consecutive powers. -/
theorem tagged_log_concave {n i : ℕ} (hi : i+2 ≤ z n) :
    let f := fun j => (b n (wt n)).coeff (exponent n j)
    f i * f (i+2) ≤ f (i+1)^2 ∧
      (f i * f (i+2) = f (i+1)^2 ↔ i+1 < gap n) := by
  dsimp only
  rw [b_coeff hi, b_coeff (by omega : i ≤ z n), b_coeff (by omega : i+1 ≤ z n)]
  exact ⟨c_log_concave _ _, c_equality_iff (by omega)⟩

end Tags
end SequenceProofs
