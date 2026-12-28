module

public import SequenceProofs.Permutations
public import Mathlib.Data.Nat.Choose.Lucas

/-!
# Kurkov's binary transforms

The factor reduced modulo 2 is just the binomial coefficient. The forward
sum is in the natural numbers and the signed inverse is in the integers.
-/

@[expose] public section

open Finset

namespace SequenceProofs

/-- Lucas's criterion, phrased as containment of the sets of one-bits. -/
theorem choose_mod_two (n k : ℕ) :
    n.choose k % 2 = if support k ⊆ support n then 1 else 0 := by
  let w := max n.size k.size
  have hn : n < 2 ^ w := Nat.size_le.mp (le_max_left _ _)
  have hk : k < 2 ^ w := Nat.size_le.mp (le_max_right _ _)
  have h := Choose.lucas_theorem_nat hn hk
  unfold Nat.ModEq at h
  rw [h]
  split
  · rename_i hsub
    have ho : (∏ i ∈ range w, (n / 2^i % 2).choose (k / 2^i % 2)) = 1 := by
      refine prod_eq_one fun i _ => ?_
      rcases Nat.mod_two_eq_zero_or_one (k / 2^i) with he | he
      · rw [he, Nat.choose_zero_right]
      · rw [mem_support_iff.mp (hsub (mem_support_iff.mpr he)), he, Nat.choose_self]
    rw [ho]
  · rename_i hsub
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hsub
    have hn0 : n / 2 ^ i % 2 = 0 := by
      rw [mem_support_iff] at hi'
      omega
    rw [prod_eq_zero (support_subset hk hi) (by
      rw [hn0, mem_support_iff.mp hi]
      decide)]
    rfl

/-- Reindex a sum over submasks as a sum over integers no larger than n. -/
theorem submask_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ k ∈ range (n+1), if support k ⊆ support n then f k else 0) =
      ∑ t ∈ (support n).powerset, f (encode t) := by
  rw [← sum_filter]
  refine sum_bij' (fun k _ => support k) (fun t _ => encode t) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_powerset.mpr (mem_filter.mp hk).2
  · intro t ht
    have hs := mem_powerset.mp ht
    have hle := encode_mono hs
    rw [encode_support] at hle
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), by simpa using hs⟩
  · exact fun k _ => encode_support k
  · exact fun t _ => support_encode t
  · intro k _
    simp

/-- Split the permitted permutations into their mutually disjoint exact masks. -/
theorem allowed_partition (w : ℕ) (s : Finset ℕ) :
    allowed w s = ∑ t ∈ s.powerset, countAt w t := by
  simp only [allowed, countAt_drops, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp only [sum_ite_eq, mem_powerset]

/-- A284005, March 10, 2023. All n, including the empty word. -/
theorem a284005_binomial_transform (n : ℕ) :
    a284005 n = ∑ k ∈ range (n+1), (n.choose k % 2) * a329369 k := by
  simp only [choose_mod_two, ite_mul, one_mul, zero_mul]
  rw [submask_sum n a329369, ← allowed_eq (Nat.lt_size_self n), allowed_partition]
  refine sum_congr rfl ?_
  intro t ht
  have h := (mem_powerset.mp ht).trans (support_subset (Nat.lt_size_self n))
  simpa only [support_encode] using width_independent (encode_lt h)

/-- A329369, December 15, 2021. Signed inverse of the modulo-two binomial transform. -/
theorem a329369_inverse_transform (n : ℕ) :
    (a329369 n : ℤ) =
      ∑ k ∈ range (n+1), (-1 : ℤ) ^ (wt n - wt k) *
        ↑(n.choose k % 2) * (a284005 k : ℤ) := by
  simp only [choose_mod_two, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul]
  rw [submask_sum n (fun k => (-1 : ℤ) ^ (wt n - wt k) * a284005 k),
      ← exactPoly_one_support (Nat.lt_size_self n)]
  unfold exactPoly invert
  refine sum_congr rfl ?_
  intro t ht
  have h := (mem_powerset.mp ht).trans (support_subset (Nat.lt_size_self n))
  have hp := prefixProd_one (encode_lt h)
  rw [support_encode] at hp
  simp only [wt, support_encode, hp]

end SequenceProofs
