module

public import SequenceProofs.Boundary

/-!
Extra check on A329369 (9) and A379817 (4). All cells and both factors
in the recurrence use ordinary integer arithmetic, even outside a row.
No positivity assumption on a competing array or its first row is made.
-/

@[expose] public section

namespace SequenceProofs
namespace SignedBoundary

structure Rules (c : ℕ → ℕ → ℤ) : Prop where
  base : ∀ n, c n 0 = (a341392 n : ℤ)
  zero : ∀ k, c 0 (k+1) = 0
  odd : ∀ n k, 0 < n →
    c (2*n+1) (k+1) = c n (k+1) + ((wt n : ℤ) - (k+1) + 2) * c n k
  even : ∀ n k, 0 < n →
    c (2*n) (k+1) = ((wt n : ℤ) - (k+1) + 1) * c (2*n+1) (k+1)

def canonical (n k : ℕ) : ℤ := (aux n k : ℤ)

theorem model : Rules canonical := by
  constructor
  · simp [canonical]
  · simp [canonical]
  · intro n k _
    unfold canonical
    rw [aux_odd, Nat.cast_add, Nat.cast_mul]
    by_cases h : k ≤ wt n
    · rw [show ((wt n + 2 - (k+1) : ℕ) : ℤ) = (wt n : ℤ) - (k+1) + 2 by omega]
    · rw [show aux n k = 0 by simp [aux, h]]
      simp
  · intro n k _
    unfold canonical
    rw [aux_even, Nat.cast_mul]
    by_cases h : k ≤ wt n
    · rw [show ((wt n + 1 - (k+1) : ℕ) : ℤ) = (wt n : ℤ) - (k+1) + 1 by omega]
    · rw [show aux (2*n+1) (k+1) = 0 by simp [aux, wt_odd, h]]
      simp

def Seed (c : ℕ → ℕ → ℤ) : Prop := ∀ k, c 1 (k+1) = if k = 0 then 1 else 0

theorem model_seed : Seed canonical := by
  intro k
  rw [canonical, aux_firstRow k]
  split <;> simp

theorem unique {c : ℕ → ℕ → ℤ} (hc : Rules c) (seed : Seed c) : c = canonical := by
  funext n k
  induction n using Nat.binaryRec' generalizing k with
  | zero =>
    cases k with
    | zero => rw [hc.base, model.base]
    | succ k => rw [hc.zero, model.zero]
  | bit b n hb ih =>
    cases k with
    | zero => rw [hc.base, model.base]
    | succ k =>
      cases b with
      | false =>
        have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; cases hb h)
        simp only [Nat.bit_false]
        rw [hc.even n k hn, model.even n k hn, hc.odd n k hn, model.odd n k hn, ih, ih]
      | true =>
        simp only [Nat.bit_true]
        by_cases hn : n = 0
        · subst n
          exact (seed k).trans (model_seed k).symm
        have hp := Nat.pos_of_ne_zero hn
        rw [hc.odd n k hp, model.odd n k hp, ih, ih]

/-- At each column, subtract two solutions along the all-ones words.
If the previous column agrees, the difference stays constant. A diagonal
value therefore pins down that whole column on all-ones words. -/
theorem along_ones {c : ℕ → ℕ → ℤ} (hc : Rules c)
    (h : ∀ n, (a329369 n : ℤ) = c n (wt n)) (k r : ℕ) :
    c (2^(r+1)-1) k = canonical (2^(r+1)-1) k := by
  induction k generalizing r with
  | zero => rw [hc.base, model.base]
  | succ k ih =>
    have fixed (t : ℕ) :
        c (2^(t+1)-1) (k+1) - canonical (2^(t+1)-1) (k+1) =
        c 1 (k+1) - canonical 1 (k+1) := by
      induction t with
      | zero => rfl
      | succ t he =>
        rw [mersenne_succ (t+1), hc.odd _ _ (ones_pos t), model.odd _ _ (ones_pos t),
          ih t, add_sub_add_right_eq_sub, he]
    apply sub_eq_zero.mp
    rw [fixed r, ← fixed k]
    have hs := h (2^(k+1)-1)
    rw [wt_mersenne] at hs
    rw [← hs, canonical, a329369_aux, wt_mersenne, sub_self]

theorem diagonal_iff {c : ℕ → ℕ → ℤ} (hc : Rules c) :
    (∀ n, (a329369 n : ℤ) = c n (wt n)) ↔ Seed c := by
  constructor
  · intro h k
    exact (along_ones hc h (k+1) 0).trans (model_seed k)
  · intro seed n
    rw [unique hc seed, canonical, a329369_aux]

theorem triangle_iff {c : ℕ → ℕ → ℤ} (hc : Rules c) :
    (∀ n k, k ≤ wt n → a379817 n k = (c n (wt n-k) : ℚ)) ↔ Seed c := by
  constructor
  · intro ht
    apply (diagonal_iff hc).mp
    intro n
    have he := ht n 0 (Nat.zero_le _)
    rw [(a379817_edges n).1, Nat.sub_zero] at he
    exact_mod_cast he
  · intro seed n k hk
    rw [unique hc seed, canonical, Int.cast_natCast]
    exact a379817_reversed hk

end SignedBoundary
end SequenceProofs
