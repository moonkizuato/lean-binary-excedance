module

public import SequenceProofs.A379817

/-!
# Which initial value is needed?

The phrase "for n > 0" in the two OEIS recurrences can be read as applying
to both rules. In that reading neither rule computes c(1,1). We prove a
necessary and sufficient condition, and exhibit different solutions of
the restricted rules. The usual odd update at n = 0 gives c(1,1) = 1.
-/

@[expose] public section

open Finset

namespace SequenceProofs

/-- Both updates are required only for positive parents. -/
structure AuxRules (c : ℕ → ℕ → ℕ) : Prop where
  base : ∀ n, c n 0 = a341392 n
  zero : ∀ k, c 0 (k+1) = 0
  odd : ∀ n k, 0 < n →
    c (2*n+1) (k+1) = c n (k+1) + (wt n + 2 - (k+1)) * c n k
  even : ∀ n k, 0 < n →
    c (2*n) (k+1) = (wt n + 1 - (k+1)) * c (2*n+1) (k+1)

theorem aux_rules : AuxRules aux :=
  ⟨aux_base, aux_zero_succ, fun n k _ => aux_odd n k, fun n k _ => aux_even n k⟩

@[simp] theorem wt_one : wt 1 = 1 := by
  simpa using wt_odd 0

@[simp] theorem aux_one_one : aux 1 1 = 1 := by
  simpa using (a329369_aux 1).symm

/-- The missing part of the first row is exactly what the odd update at
n = 0 would give. -/
def FirstRow (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k, c 1 (k+1) = if k = 0 then 1 else 0

theorem aux_firstRow : FirstRow aux := by
  intro k
  cases k with
  | zero => exact aux_one_one
  | succ k => simp [aux]

theorem aux_unique {c : ℕ → ℕ → ℕ} (hc : AuxRules c) (seed : FirstRow c) :
    c = aux := by
  funext n k
  induction n using Nat.binaryRec' generalizing k with
  | zero =>
    cases k with
    | zero => rw [hc.base, aux_base]
    | succ k => rw [hc.zero, aux_zero_succ]
  | bit b n hb ih =>
    cases k with
    | zero => rw [hc.base, aux_base]
    | succ k =>
      cases b with
      | false =>
        have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; cases hb h)
        simp only [Nat.bit_false]
        rw [hc.even n k hn, aux_even, hc.odd n k hn, aux_odd, ih, ih]
      | true =>
        simp only [Nat.bit_true]
        by_cases hn : n = 0
        · subst n
          exact (seed k).trans (aux_firstRow k).symm
        rw [hc.odd n k (Nat.pos_of_ne_zero hn), aux_odd, ih, ih]

theorem ones_pos (r : ℕ) : 0 < 2^(r+1)-1 := by
  rw [mersenne_succ]
  omega

theorem ones_le {c : ℕ → ℕ → ℕ} (hc : AuxRules c) (r k : ℕ) :
    c 1 (k+1) ≤ c (2^(r+1)-1) (k+1) := by
  induction r with
  | zero => exact le_refl _
  | succ r ih =>
    rw [mersenne_succ (r+1), hc.odd _ _ (ones_pos r)]
    exact ih.trans (Nat.le_add_right _ _)

theorem a329369_ones (r : ℕ) : a329369 (2^r-1) = 1 := by
  rw [← row_first, row_mersenne, Nat.stirlingSecond_one_right]

/-- No out-of-range vanishing assumptions are imposed on c. -/
theorem diagonal_iff_firstRow {c : ℕ → ℕ → ℕ} (hc : AuxRules c) :
    (∀ n, a329369 n = c n (wt n)) ↔ FirstRow c := by
  constructor
  · intro he k
    cases k with
    | zero => simpa using (he 1).symm
    | succ k =>
      have hh (r : ℕ) : c (2^r-1) r = 1 := by
        simpa only [wt_mersenne, a329369_ones] using (he (2^r-1)).symm
      have h := hh (k+2)
      rw [mersenne_succ (k+1), hc.odd _ _ (ones_pos k), wt_mersenne, hh (k+1),
        show k + 1 + 2 - (k+2) = 1 by omega, one_mul] at h
      have := ones_le hc k (k+1)
      rw [ite_eq_right (Nat.succ_ne_zero k)]
      omega
  · intro seed
    rw [aux_unique hc seed]
    exact a329369_aux

theorem triangle_iff_firstRow {c : ℕ → ℕ → ℕ} (hc : AuxRules c) :
    (∀ n k, k ≤ wt n → a379817 n k = (c n (wt n-k) : ℚ)) ↔ FirstRow c := by
  constructor
  · intro he
    apply (diagonal_iff_firstRow hc).mp
    intro n
    have h := he n 0 (Nat.zero_le _)
    rw [(a379817_edges n).1, Nat.sub_zero] at h
    exact Nat.cast_injective (R := ℚ) h
  · intro seed
    rw [aux_unique hc seed]
    exact fun _ _ h => a379817_reversed h

/-- An independent recursive construction with a freely chosen c(1,1). -/
def seeded (v n k : ℕ) : ℕ :=
  if k = 0 then a341392 n
  else if n = 0 then 0
  else if n = 1 then if k = 1 then v else 0
  else
    let m := n / 2
    let a := seeded v m k + (wt m + 2 - k) * seeded v m (k-1)
    if n % 2 = 1 then a else (wt m + 1 - k) * a
termination_by n
decreasing_by all_goals omega

theorem seeded_rules (v : ℕ) : AuxRules (seeded v) := by
  constructor
  · intro n
    rw [seeded]
    simp
  · intro k
    rw [seeded]
    simp
  · intro n k hn
    rw [seeded]
    simp [hn.ne', show (2*n+1)/2 = n by omega]
  · intro n k hn
    conv_rhs => rw [seeded]
    rw [seeded]
    simp [hn.ne', show 2*n ≠ 1 by omega, show (2*n+1)/2 = n by omega]

/-- The positive-parent interpretation alone does not force Conjecture 9. -/
theorem restricted_rules_insufficient :
    ∃ c, AuxRules c ∧ c 1 (wt 1) ≠ a329369 1 := by
  refine ⟨seeded 0, seeded_rules 0, ?_⟩
  rw [wt_one, a329369_one, seeded]
  decide

end SequenceProofs
