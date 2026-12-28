module

public import Sharp.Envelope

/-! Projective decoding with arbitrary positive weights, without a parity assumption. -/
@[expose] public section

namespace Sharp
namespace Weighted
open Finset SequenceProofs

variable {R : Type*} [CommRing R]

def up (a v : ℕ → R) : ℕ → R
  | 0 => a 0 * v 0
  | i+1 => v i + a (i+1) * v (i+1)

def down (a v : ℕ → R) (i : ℕ) := a i * (v i + a (i+1) * v (i+1))

def emptyRow (i : ℕ) : R := if i = 0 then 1 else 0

def T (a : ℕ → R) : ℕ → ℕ → R :=
  Nat.binaryRec (motive:=fun _ => ℕ → R) emptyRow
    (fun b _ v => if b then up a v else down a v)

@[simp] theorem T_nil (a : ℕ → R) (i : ℕ) :
    T a 0 i = if i = 0 then 1 else 0 := by
  rw [T, Nat.binaryRec_zero, emptyRow]

theorem T_one (a : ℕ → R) (n : ℕ) : T a (2*n+1) = up a (T a n) := by
  rw [show 2*n+1 = Nat.bit true n from rfl, T, Nat.binaryRec_eq true n (.inr (fun _ => rfl))]
  rfl

theorem T_zero {a : ℕ → R} (a0 : a 0 = 1) (n : ℕ) : T a (2*n) = down a (T a n) := by
  have h : down a emptyRow = emptyRow := by
    funext i
    cases i <;> simp [down, emptyRow, a0]
  rw [show 2*n = Nat.bit false n from rfl, T, Nat.binaryRec_eq false n (.inl h)]
  rfl

def coeff (a : ℕ → R) (i : ℕ) : R := ∏ j ∈ range i, -a j
def test (a v : ℕ → R) (m : ℕ) : R := ∑ i ∈ range (m+1), coeff a i * v i

theorem coeff_next (a : ℕ → R) (i : ℕ) : coeff a (i+1) = coeff a i * -a i :=
  prod_range_succ _ _

theorem test_up (a v : ℕ → R) (m : ℕ) :
    test a (up a v) m = coeff a m * a m * v m := by
  induction m with
  | zero => simp [test, up, mul_assoc]
  | succ m ih =>
    unfold test at ih ⊢
    rw [sum_range_succ, ih, up, coeff_next]
    ring

theorem test_down (a v : ℕ → R) (m : ℕ) :
    test a (down a v) m = a 0 * v 0 + coeff a m * a m * a (m+1) * v (m+1) := by
  induction m with
  | zero => simp [test, down, coeff]; ring
  | succ m ih =>
    unfold test at ih ⊢
    rw [sum_range_succ, ih, down, coeff_next]
    ring

theorem test_scale {a v u : ℕ → R} {x y : R} (h : ∀ i, x * v i = y * u i) (m : ℕ) :
    x * test a v m = y * test a u m := by
  simp only [test, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm x, h i, mul_left_comm y]

variable {a : ℕ → R}

theorem T_off (a0 : a 0 = 1) (n i : ℕ) (hi : wt n < i) : T a n i = 0 := by
  induction n using Nat.binaryRec generalizing i with
  | zero =>
    simp only [wt_zero] at hi
    simp [hi.ne']
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false, wt_even] at hi
      rw [Nat.bit_false, T_zero a0, down, ih i hi, ih (i+1) (by omega)]
      simp
    | true =>
      rw [Nat.bit_true, wt_odd] at hi
      rw [Nat.bit_true, T_one]
      cases i with
      | zero => omega
      | succ i => rw [up, ih i (by omega), ih (i+1) (by omega), mul_zero, add_zero]

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem T_nonneg (a0 : a 0 = 1) (ha : ∀ i, 0 < a i) (n i : ℕ) : 0 ≤ T a n i := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp; split <;> simp
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false, T_zero a0, down]
      exact mul_nonneg (ha _).le (add_nonneg (ih _) (mul_nonneg (ha _).le (ih _)))
    | true =>
      rw [Nat.bit_true, T_one]
      cases i with
      | zero => exact mul_nonneg (ha _).le (ih _)
      | succ i => exact add_nonneg (ih _) (mul_nonneg (ha _).le (ih _))

theorem T_pos (a0 : a 0 = 1) (ha : ∀ i, 0 < a i) (n : ℕ) : 0 < T a n 0 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false, T_zero a0, down, a0, one_mul]
      exact add_pos_of_pos_of_nonneg ih (mul_nonneg (ha _).le (T_nonneg a0 ha _ _))
    | true => rw [Nat.bit_true, T_one, up, a0, one_mul]; exact ih

theorem distinguish (a0 : a 0 = 1) (ha : ∀ i, 0 < a i)
    {c d : R} (hc : 0 < c) (u v : ℕ)
    (h : ∀ i, c * T a (2*u) i = d * T a (2*v+1) i) : False := by
  have ht := test_scale (a:=a) h (wt u + wt v + 1)
  rw [T_zero a0, T_one, test_down, test_up, T_off a0 u (wt u+wt v+1+1) (by omega),
    T_off a0 v _ (by omega), mul_zero, add_zero, mul_zero, mul_zero, a0, one_mul] at ht
  exact (mul_pos hc (T_pos a0 ha u)).ne' ht

theorem peel_up (ha : ∀ i, 0 < a i) {c d : R} {u v : ℕ → R}
    (h : ∀ i, c * up a u i = d * up a v i) (i : ℕ) : c * u i = d * v i := by
  induction i with
  | zero =>
    have e := h 0
    rw [up,up,mul_left_comm c,mul_left_comm d] at e
    exact mul_left_cancel₀ (ha _).ne' e
  | succ i ih =>
    have e := h (i+1)
    rw [up,up,mul_add,mul_add,ih,mul_left_comm c,mul_left_comm d] at e
    exact mul_left_cancel₀ (ha _).ne' (add_left_cancel e)

theorem peel_down (a0 : a 0 = 1) (ha : ∀ i, 0 < a i) {c d : R} {u v : ℕ}
    (h : ∀ i, c * down a (T a u) i = d * down a (T a v) i) (i : ℕ) :
    c * T a u i = d * T a v i := by
  suffices ∀ m j, wt u < j+m → wt v < j+m → c*T a u j = d*T a v j from
    this (wt u+wt v+1) i (by omega) (by omega)
  intro m
  induction m with
  | zero =>
    intro j hu hv
    rw [T_off a0 u j hu, T_off a0 v j hv, mul_zero, mul_zero]
  | succ m ih =>
    intro j hu hv
    have e := h j
    rw [down,down,mul_left_comm c,mul_left_comm d] at e
    have e' := mul_left_cancel₀ (ha _).ne' e
    rw [mul_add,mul_add,mul_left_comm c,mul_left_comm d,
      ih (j+1) (by omega) (by omega)] at e'
    exact add_right_cancel e'

end Weighted
end Sharp
