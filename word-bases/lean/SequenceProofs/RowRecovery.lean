module

public import SequenceProofs.AdjointRows

/-!
# Recovering a binary word from its normalized triangle row

Column 0 is odd. Column 1 records the final bit modulo two.
The odd step can be undone from left to right. The even step can be
undone from right to left, using the zero extension of the finite row.
-/

@[expose] public section

namespace SequenceProofs
namespace Mirror

theorem first_odd (n : ℕ) : row n 0 % 2 = 1 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false, row_even, Nat.zero_add, one_mul, Nat.add_comm, Nat.mul_add_mod, ih]
    | true => rw [Nat.bit_true, row_odd_zero, ih]

theorem first_pos (n : ℕ) : 0 < row n 0 := by
  have := first_odd n
  omega

theorem second_bit (n : ℕ) : row n 1 % 2 = n % 2 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n _ =>
    cases b with
    | false =>
      rw [Nat.bit_false, row_even, Nat.mul_mod_right, Nat.mul_mod_right]
    | true =>
      rw [Nat.bit_true, row_odd_succ n 0, Nat.add_comm (row n 0), Nat.mul_add_mod,
        first_odd, Nat.mul_add_mod]

/-- Removing the last bit preserves a proportionality with the same scalars. -/
private theorem peel_one {x y a b : ℕ}
    (h : ∀ i, a * row (2*x+1) i = b * row (2*y+1) i) (i : ℕ) :
    a * row x i = b * row y i := by
  induction i with
  | zero => simpa only [row_odd_zero] using h 0
  | succ i ih =>
    have e := h (i+1)
    rw [row_odd_succ, row_odd_succ, mul_add, mul_add, ih,
      mul_left_comm a, mul_left_comm b] at e
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel e)

private theorem peel_zero {x y a b : ℕ}
    (h : ∀ i, a * row (2*x) i = b * row (2*y) i) (i : ℕ) :
    a * row x i = b * row y i := by
  suffices ∀ r i, wt x < i+r → wt y < i+r → a * row x i = b * row y i from
    this (wt x+wt y+1) i (by omega) (by omega)
  intro r
  induction r with
  | zero =>
    intro i hx hy
    rw [row_vanish (by omega : wt x < i), row_vanish (by omega : wt y < i),
      mul_zero, mul_zero]
  | succ r ih =>
    intro i hx hy
    have e := h i
    rw [row_even, row_even, mul_left_comm a (i+1), mul_left_comm b (i+1)] at e
    have ee := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) e
    rw [mul_add, mul_add, mul_left_comm a (i+2), mul_left_comm b (i+2),
      ih (i+1) (by omega) (by omega)] at ee
    exact Nat.add_right_cancel ee

private theorem recover_odd_scalars {a b : ℕ} (ha : a%2 = 1) (hb : b%2 = 1) (x y : ℕ)
    (h : ∀ i, a * row x i = b * row y i) : x = y := by
  by_cases hz : x+y = 0
  · omega
  have bit := congrArg (· % 2) (h 1)
  simp only [Nat.mul_mod, ha, hb, second_bit, one_mul, Nat.mod_mod] at bit
  let u := x/2
  let v := y/2
  rcases Nat.mod_two_eq_zero_or_one x with hx|hx
  · have ex : x = 2*u := by unfold u; omega
    have ey : y = 2*v := by unfold v; omega
    rw [ex, ey] at h
    have he := recover_odd_scalars ha hb u v (peel_zero h)
    omega
  · have ex : x = 2*u+1 := by unfold u; omega
    have ey : y = 2*v+1 := by unfold v; omega
    rw [ex, ey] at h
    have he := recover_odd_scalars ha hb u v (peel_one h)
    omega
termination_by x+y
decreasing_by all_goals omega

/-- Distinct rows remain distinct after normalization by any positive scalar. -/
theorem recover {a b x y : ℕ} (ha : 0 < a)
    (h : ∀ i, a * row x i = b * row y i) : x = y := by
  refine recover_odd_scalars (first_odd y) (first_odd x) x y ?_
  intro i
  apply Nat.eq_of_mul_eq_mul_left ha
  calc
    a * (row y 0 * row x i) = row y 0 * (a * row x i) := by ring
    _ = row y 0 * (b * row y i) := by rw [h i]
    _ = (b * row y 0) * row y i := by ring
    _ = _ := by rw [← h 0]; ring

/-- Read directly from the (rational) OEIS entries. -/
theorem a379817_projective (x y : ℕ) :
    (∀ i, a379817 x i * a379817 y 0 = a379817 y i * a379817 x 0) ↔ x = y := by
  constructor
  · intro h
    apply recover (b := row x 0) (first_pos y)
    intro i
    have e := h i
    simp only [a379817_eq_row] at e
    rw [mul_comm, mul_comm (row y i : ℚ)] at e
    exact_mod_cast e
  · rintro rfl _
    rfl

end Mirror
end SequenceProofs
