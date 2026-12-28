module

public import SequenceProofs.PrefixProduct

/-!
# The rational recurrence in A329369 (10)

The difference of two successive masses is the coefficient at a
single prefix. Its exact range follows by strong induction on the
word. The telescoping sum gives the original untagged count.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Tags

open RowPoly

/-- A080791. At zero there are no nonleading zeros. -/
def z (n : ℕ) : ℕ := n.size - wt n

theorem wt_le_size (n : ℕ) : wt n ≤ n.size := by
  simpa only [wt, card_range] using card_le_card (support_subset (Nat.lt_size_self n))

@[simp] theorem z_zero : z 0 = 0 := by simp [z]

theorem z_decompose {n : ℕ} (hn : 0 < n) : z n = z (low n) + gap n := by
  have hl : (low n).size ≤ Nat.log 2 n := Nat.size_le.mpr (low_lt hn)
  have hw := wt_le_size (low n)
  rw [z, z, size_of_pos hn, wt_low hn, gap]
  omega

theorem mass_start (n : ℕ) : mass n 0 = a329369 n := by
  rw [mass, flow_zero (Nat.lt_size_self _), row_first]

theorem mass_empty (k : ℕ) : mass 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => rw [mass_start]; simp
  | succ k => rw [mass, Nat.size_zero, flow_above (Nat.succ_pos _), ite_eq_right (Nat.succ_ne_zero _)]

@[simp] theorem c_empty (k : ℕ) : c 0 k = if k = 0 then 1 else 0 := by
  simp [c, mass_empty, apply_ite (Nat.cast : ℕ → ℚ)]

theorem c_mass {n : ℕ} (hn : 0 < n) (k : ℕ) :
    c n k = prefixFactor n k * mass (low n) (k-gap n) := by
  have hl : low n < 2^Nat.log 2 n := low_lt hn
  by_cases hk : k ≤ Nat.log 2 n
  · have h := flow_ratio hl hk
    rw [show 2^Nat.log 2 n+low n = n from low_decomp hn, ← size_of_pos hn, flow_pad hl] at h
    rw [prefixFactor_eq hn]
    exact h
  · have hx := Nat.size_le.mpr hl
    have hd : n.size ≤ k := by rw [size_of_pos hn]; omega
    have he : (low n).size < k-gap n := by unfold gap; omega
    rw [c, mass_bound hn hd, mass_bound hn (by omega : n.size ≤ k+1), mass, flow_above he]
    simp

theorem mass_vanish (n k : ℕ) (h : z n < k) : mass n k = 0 := by
  by_cases hn : n = 0
  · subst n
    simp only [z_zero] at h
    rw [mass_empty, ite_eq_right h.ne']
  by_cases hk : n.size ≤ k
  · exact mass_bound (Nat.pos_of_ne_zero hn) hk
  have hp := Nat.pos_of_ne_zero hn
  rw [z_decompose hp] at h
  have h1 := mass_vanish (low n) (k-gap n) (by omega)
  have h2 := mass_vanish n (k+1) (by rw [z_decompose hp]; omega)
  have ht := c_mass hp k
  rw [h1, c, h2] at ht
  simpa only [Nat.cast_zero, sub_zero, mul_zero, Nat.cast_eq_zero] using ht
termination_by (n, n.size - k)
decreasing_by
  · exact Prod.Lex.left _ _ (low_smaller hn)
  · exact Prod.Lex.right _ (by omega)

theorem c_positive {n k : ℕ} (h : k ≤ z n) : 0 < c n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [z_zero] at h
      simp [Nat.eq_zero_of_le_zero h]
    have hp := Nat.pos_of_ne_zero hn
    rw [z_decompose hp] at h
    have ht := ih _ (low_smaller hn) (show k-gap n ≤ z (low n) by omega)
    rw [c] at ht
    rw [c_mass hp, prefixFactor_eq hp]
    exact mul_pos (mult_pos _ _ _) (lt_of_le_of_lt (Nat.cast_nonneg _) (sub_pos.mp ht))

theorem c_vanish {n k : ℕ} (h : z n < k) : c n k = 0 := by
  rw [c, mass_vanish n k h, mass_vanish n (k+1) (by omega), sub_self]

theorem c_integer (n k : ℕ) : ∃ v : ℕ, c n k = v := by
  by_cases h : k ≤ z n
  · have he := c_positive h
    rw [c] at he
    have hm : mass n (k+1) ≤ mass n k := by exact_mod_cast (sub_pos.mp he).le
    exact ⟨mass n k - mass n (k+1), (Nat.cast_sub hm).symm⟩
  · exact ⟨0, by rw [c_vanish (lt_of_not_ge h), Nat.cast_zero]⟩

theorem suffix_total (n k : ℕ) :
    (mass n k : ℚ) = ∑ j ∈ Icc k (z n), c n j := by
  by_cases h : k ≤ z n
  · have he : Icc k (z n) = Ico k (z n+1) := by ext; simp
    rw [he]
    have ht := sum_Ico_sub (fun j => -(mass n j : ℚ)) (show k ≤ z n+1 by omega)
    rw [mass_vanish n (z n+1) (Nat.lt_succ_self _)] at ht
    simpa only [neg_sub_neg, Nat.cast_zero, sub_zero, c] using ht.symm
  · rw [mass_vanish n k (lt_of_not_ge h), Icc_eq_empty_of_lt (lt_of_not_ge h)]
    simp

/-- Natural subtraction in the lower endpoint implements max(0,k-g). -/
theorem c_recurrence {n : ℕ} (hn : 0 < n) (k : ℕ) :
    c n k = prefixFactor n k *
      ∑ j ∈ Icc (k + z (low n) - z n) (z (low n)), c (low n) j := by
  rw [c_mass hn, suffix_total, z_decompose hn,
    show k+z (low n)-(z (low n)+gap n) = k-gap n by omega]

theorem c_total (n : ℕ) : (a329369 n : ℚ) = ∑ k ∈ Icc 0 (z n), c n k := by
  rw [← suffix_total, mass_start]

end Tags
end SequenceProofs
