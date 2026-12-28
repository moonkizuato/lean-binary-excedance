module

public import SequenceProofs.MO434911

/-!
# Signed version of the one-gap sums

The source explicitly sets negative columns to zero. The comparison
below also uses integer subtraction for the short coefficient.
-/
@[expose] public section

open Finset

namespace SequenceProofs
namespace SignedGap

/-- In MO 434911 a negative column has value zero. -/
def S (n : ℕ) (k : ℤ) : ℚ :=
  if k < 0 then 0 else Nat.stirlingSecond n k.toNat

theorem S_sub (n i j : ℕ) (hn : 0 < n) :
    S n ((i : ℤ) - j) = (Nat.stirlingSecond n (i-j) : ℚ) := by
  unfold S
  split
  · rw [show i-j = 0 by omega]
    cases n with
    | zero => omega
    | succ n => simp
  · rw [show ((i : ℤ) - j).toNat = i - j by omega]

theorem model_exists : ∃ q a : ℕ → ℕ, MO434911.Rules q a :=
  ⟨_, _, MO434911.model⟩

/-- The posted identity, retaining signed subtractions, division before
multiplication and the complete unbounded parameter range. The natural
interval j = 0,...,p−2 is empty at p = 1 and has p−1 terms otherwise. -/
theorem original_signed (q a : ℕ → ℕ)
    (qodd : ∀ t, q (2*t+1) = 0)
    (qeven : ∀ t, 0 < t → q (2*t) = q t + 1)
    (base : a 0 = 1) (odd : ∀ t, a (2*t+1) = a t)
    (even : ∀ t, 0 < t → a (2*t) = a t + a (t-2^q t) + a (2*t-2^q t))
    (n m p : ℕ) (hn : 2 < n) (hp : 0 < p) (hl : p < n - 1) :
    (a (2^m*(2^n-2^p-1)) : ℚ) =
      ∑ i ∈ Icc 1 n, (i.factorial:ℚ) * (i:ℚ)^m * (-1)^(n-i) *
       (((i:ℚ)-p+1)*Nat.stirlingSecond n i - S (n-p) ((i:ℤ)-p) +
        ∑ j ∈ range (p-1),
          (((p:ℚ)-j-1) / j.factorial) * S (n-p) ((i:ℤ)-j) *
           ∑ k ∈ range (j+1), ((i:ℚ)-k)^p * j.choose k * (-1)^k) := by
  have rules : MO434911.Rules q a := ⟨qodd,qeven,base,odd,even⟩
  rw [MO434911.original q a rules n m p hn hp hl]
  have hnp : 0 < n-p := by omega
  simp only [S_sub (n-p) _ _ hnp, div_mul_eq_mul_div]

open RisingRows

/-- An explicit proof that natural subtraction never truncates the
coefficient in the short formula. -/
theorem no_truncation (n p i : ℕ) (hl : p < n) :
    (∑ j ∈ range (p+1), p.choose j * Nat.stirlingSecond (n-p+j) (i-1))
        ≤ Nat.stirlingSecond (n+1) i := by
  obtain ⟨s, hs⟩ : ∃ s, n = s+1+p := ⟨n-p-1, by omega⟩
  subst n
  rw [Nat.add_sub_cancel, ← missing_transition]
  exact Nat.le_add_left _ _

theorem simplified_signed (q a : ℕ → ℕ) (hr : MO434911.Rules q a)
    (n m p : ℕ) (hl : p < n) :
    (a (2^m*(2^n-2^p-1)) : ℤ) =
      ∑ i ∈ Icc 1 n, (i.factorial:ℤ) * (i:ℤ)^m * (-1)^(n-i) *
        ((Nat.stirlingSecond (n+1) i : ℤ) -
          ∑ j ∈ range (p+1), (p.choose j:ℤ) * Nat.stirlingSecond (n-p+j) (i-1)) := by
  rw [MO434911.simplified q a hr n m p hl]
  refine sum_congr rfl ?_
  intro i _
  rw [Nat.cast_sub (no_truncation n p i hl), Nat.cast_sum]
  simp only [Nat.cast_mul]

end SignedGap
end SequenceProofs
