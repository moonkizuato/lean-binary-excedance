module

public import SequenceProofs.BlockExpansion
public import SequenceProofs.RunLengths

/-!
# A373183, Conjecture 3

The recursive definition specifies polynomials c(n,x) by their leading
runs of bits. We prove existence and uniqueness for this recursion.
The all-ones base case includes the empty word.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Blocks

open RowPoly Polynomial

/-- The auxiliary p(n,k), writing n by its leading ones s and suffix t. -/
noncomputable def piece (c : ℕ → ℤ[X]) (s t k : ℕ) : ℤ[X] :=
  if k = s then c (joined s t)
  else ∑ q ∈ range (k+1), C (L s k q) * c (joined q t)

/-- The double sum from the entry. -/
noncomputable def combine (c : ℕ → ℤ[X]) (s g t : ℕ) : ℤ[X] :=
  ∑ i ∈ range (s+1), piece c s t (s-i) *
    C (∑ j ∈ range (i+1), ((s-j+1 : ℕ) : ℤ)^g * i.choose j * (-1)^j)

def LeadingRules (c : ℕ → ℤ[X]) : Prop :=
  (∀ s, c (2^s-1) = X^(s+1)) ∧
  (∀ n, flip n ≠ 0 → c n = combine c (ones n) (gapLen n) (tail n))

theorem act_ones (s t : ℕ) :
    act t.size t (X^(s+1)) = R (joined s t) := by
  rw [← R_ones, act_suffix (Nat.lt_size_self _), joined]

theorem piece_P {s k : ℕ} (hk : k ≤ s) (t : ℕ) :
    act t.size t (P s k) = piece R s t k := by
  rw [piece]
  split
  · rename_i h
    rw [h, P_last, act_ones]
  · rw [P_sum hk, act_sum]
    refine sum_congr rfl ?_
    intro q _
    rw [act_mul, act_ones]

theorem leading_block (s g t : ℕ) : R (block s g t) = combine R s g t := by
  have h := act_suffix (Nat.two_pow_pos g) (2^s-1)
  rw [add_zero, R_ones, block_expansion] at h
  rw [block, ← act_suffix (Nat.lt_size_self _), ← h, act_sum, combine]
  refine sum_congr rfl ?_
  intro i hi
  rw [act_mul, piece_P (Nat.sub_le s i), mul_comm, diff_sum]
  congr 2
  refine sum_congr rfl ?_
  intro j hj
  have hl := (mem_range_succ_iff.mp hj).trans (mem_range_succ_iff.mp hi)
  rw [Nat.cast_succ, Nat.cast_sub hl, show (s : ℤ)+1-j = s-j+1 by ring]
  ring

theorem R_rules : LeadingRules R := by
  refine ⟨R_ones, ?_⟩
  intro n hn
  have h := leading_block (ones n) (gapLen n) (tail n)
  rw [(decompose hn).2.2] at h
  exact h

theorem combine_congr {c f : ℕ → ℤ[X]} {s g t : ℕ}
    (hs : 0 < s) (hg : 0 < g)
    (h : ∀ u < block s g t, c u = f u) :
    combine c s g t = combine f s g t := by
  refine sum_congr rfl ?_
  intro i _
  unfold piece
  split
  · rw [h _ (joined_lt hs hg (le_refl s) t)]
  · congr 1
    refine sum_congr rfl ?_
    intro q hq
    rw [h _ (joined_lt hs hg ((mem_range_succ_iff.mp hq).trans (Nat.sub_le _ _)) t)]

theorem leading_unique {c : ℕ → ℤ[X]} (hc : LeadingRules c) : c = R := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : flip n = 0
    · rw [ones_word hn, hc.1, R_ones]
    obtain ⟨hs,hg,he⟩ := decompose hn
    rw [hc.2 n hn, R_rules.2 n hn]
    apply combine_congr hs hg
    rw [he]
    exact ih

/-- Every polynomial sequence satisfying the printed recurrence agrees
with A373183. The second conjunct rules out a vacuous implication. -/
theorem a373183_conjecture3 :
    (∀ c, LeadingRules c → ∀ n, R n = c n) ∧ ∃! c, LeadingRules c := by
  refine ⟨?_, R, R_rules, fun _ hc => leading_unique hc⟩
  intro c hc n
  rw [leading_unique hc]

end Blocks
end SequenceProofs
