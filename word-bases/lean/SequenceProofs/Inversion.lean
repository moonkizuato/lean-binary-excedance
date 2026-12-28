module

public import SequenceProofs.Binary
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Boolean inversion and two operators on the variable z

The transform of the indicator of containment is the indicator of equality.
This elementary cancellation will let us start from the actual set of
permutations. The parameter z keeps track of otherwise invisible leading zeros.
-/

@[expose] public section

open Finset

namespace SequenceProofs

/-- Signed sum over the submasks of a binary word. -/
def invert (s : Finset ℕ) (f : Finset ℕ → ℤ) : ℤ :=
  ∑ t ∈ s.powerset, (-1 : ℤ) ^ (s.card - t.card) * f t

theorem invert_insert {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (f : Finset ℕ → ℤ) :
    invert (insert a s) f = invert s (fun t => f (insert a t) - f t) := by
  unfold invert
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro t ht
  have hsub := mem_powerset.mp ht
  have hc := card_le_card hsub
  rw [card_insert_of_notMem ha, card_insert_of_notMem (notMem_mono hsub ha),
    show s.card + 1 - t.card = s.card - t.card + 1 by omega,
    show s.card + 1 - (t.card + 1) = s.card - t.card by omega, pow_succ]
  ring

theorem invert_congr {s : Finset ℕ} {f g : Finset ℕ → ℤ}
    (h : ∀ t ⊆ s, f t = g t) : invert s f = invert s g := by
  refine sum_congr rfl ?_
  intro t ht
  rw [h t (mem_powerset.mp ht)]

theorem invert_indicator (s x : Finset ℕ) :
    invert s (fun t => if x ⊆ t then 1 else 0) = if x = s then 1 else 0 := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    unfold invert
    rw [powerset_empty, sum_singleton]
    simp
  | @insert a s ha ih =>
    rw [invert_insert ha]
    by_cases hx : a ∈ x
    · have hx' : x = insert a s ↔ x.erase a = s := by
        constructor
        · rintro rfl
          exact erase_insert ha
        · intro h
          rw [← h, insert_erase hx]
      rw [if_congr hx' rfl rfl, ← ih (x.erase a)]
      apply invert_congr
      intro t ht
      have hn : ¬ x ⊆ t := fun h => ha (ht (h hx))
      simp only [subset_insert_iff, ite_eq_right hn, sub_zero]
    · have hne : x ≠ insert a s := by
        intro he
        exact hx (he.symm ▸ mem_insert_self _ _)
      rw [ite_eq_right hne]
      simp [invert, subset_insert_iff, erase_eq_of_notMem hx]

/-- Inclusion-exclusion on a finite family, allowing repeated masks. -/
theorem invert_count {α : Type*} [Fintype α] (s : Finset ℕ) (mask : α → Finset ℕ) :
    invert s (fun t => ↑(#{p : α | mask p ⊆ t})) = ↑(#{p : α | mask p = s}) := by
  simp only [invert, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => invert_indicator s (mask p)

/-- Exact-mask polynomial evaluated at an integer. -/
def exactPoly (w : ℕ) (s : Finset ℕ) (z : ℤ) : ℤ :=
  invert s (fun t => prefixProd w t z)

@[simp] theorem exactPoly_empty (w : ℕ) (z : ℤ) :
    exactPoly w ∅ z = z ^ w := by
  simp [exactPoly, invert, prefixProd, height]

/-- Prepending a zero multiplies the polynomial by z. -/
theorem exactPoly_pad {s : Finset ℕ} {w : ℕ} (hs : s ⊆ range w) (z : ℤ) :
    exactPoly (w+1) s z = z * exactPoly w s z := by
  unfold exactPoly invert
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro t ht
  dsimp only
  rw [prefixProd_pad ((mem_powerset.mp ht).trans hs)]
  ring

/-- Prepending a one takes the forward difference of z times the polynomial. -/
theorem exactPoly_top {s : Finset ℕ} {w : ℕ} (hs : s ⊆ range w) (z : ℤ) :
    exactPoly (w+1) (insert w s) z =
      (z+1) * exactPoly w s (z+1) - z * exactPoly w s z := by
  have hw : w ∉ s := notMem_mono hs (by simp)
  unfold exactPoly
  rw [invert_insert hw]
  unfold invert
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro t ht
  have ht' := (mem_powerset.mp ht).trans hs
  dsimp only
  rw [prefixProd_top ht', prefixProd_pad ht']
  ring

theorem exactPoly_pad_many {s : Finset ℕ} {u w : ℕ}
    (hs : s ⊆ range u) (h : u ≤ w) (z : ℤ) :
    exactPoly w s z = z ^ (w-u) * exactPoly u s z := by
  induction w, h using Nat.le_induction with
  | base => simp
  | succ w hw ih =>
    rw [exactPoly_pad (hs.trans (range_mono hw)), ih,
      show w + 1 - u = w - u + 1 by omega, pow_succ]
    ring

end SequenceProofs
