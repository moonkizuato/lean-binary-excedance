module

public import SequenceProofs.A380971Rows

/-!
# Signed binomial coordinates of the row polynomials

Changing signs makes both the digit recurrences and the sum over all
words linear. The inhomogeneous term truncates precisely at i = w.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Kurkov

def signedChoose (w i : ℕ) : ℤ := (-1:ℤ)^(w+i) * w.choose i

theorem sign_even (w : ℕ) : (-1:ℤ)^(w+w) = 1 := by
  rw [← Nat.two_mul, pow_mul, show (-1:ℤ)^2 = 1 by decide, one_pow]

theorem signed_diag (w : ℕ) : signedChoose w w = 1 := by
  simp [signedChoose]

theorem signed_above {w i : ℕ} (h : w < i) : signedChoose w i = 0 := by
  simp [signedChoose, Nat.choose_eq_zero_of_lt h]

theorem signed_left (w : ℕ) : signedChoose (w+1) 0 = -signedChoose w 0 := by
  simp [signedChoose, pow_succ]

theorem signed_step (w i : ℕ) :
    signedChoose (w+1) (i+1) = signedChoose w i - signedChoose w (i+1) := by
  simp only [signedChoose, Nat.choose_succ_succ, Nat.cast_add,
    show w+1+(i+1) = w+i+1+1 by omega, ← Nat.add_assoc, pow_succ]
  ring

theorem signed_sum_step (w : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range (w+1+1), signedChoose (w+1) i * f i) =
      ∑ i ∈ range (w+1), signedChoose w i * (f (i+1)-f i) := by
  have h : (∑ i ∈ range (w+1), signedChoose w (i+1) * f (i+1)) +
      signedChoose w 0 * f 0 = ∑ i ∈ range (w+1), signedChoose w i * f i := by
    rw [← sum_range_succ' (fun i => signedChoose w i * f i) (w+1),
      sum_range_succ, signed_above (Nat.lt_succ_self w), zero_mul, add_zero]
  rw [sum_range_succ', signed_left]
  simp only [signed_step, sub_mul, mul_sub, sum_sub_distrib]
  rw [← h]
  ring

theorem signed_inverse (w j : ℕ) :
    (∑ i ∈ range (w+1), signedChoose w i * (i.choose j : ℤ)) =
      if w = j then 1 else 0 := by
  induction w generalizing j with
  | zero => cases j <;> simp [signedChoose, Nat.choose_zero_succ]
  | succ w ih =>
    rw [signed_sum_step w (fun i => (i.choose j : ℤ))]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.choose_succ_succ, Nat.cast_add, add_sub_cancel_right, Nat.succ.injEq]
      exact ih j

def extra (w i : ℕ) : ℤ := if i < w then -(w:ℤ) * signedChoose w i else 0

theorem extra_eval (w j : ℕ) :
    (∑ i ∈ range w, extra w i * (i.choose j : ℤ)) =
      (w:ℤ)*w.choose j - if j = w then (w:ℤ) else 0 := by
  have h := signed_inverse w j
  rw [sum_range_succ, signed_diag, one_mul] at h
  calc
    _ = -(w:ℤ) * ∑ i ∈ range w, signedChoose w i * (i.choose j : ℤ) := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [extra, ite_eq_left (mem_range.mp hi), mul_assoc]
    _ = _ := by
      rw [eq_sub_of_add_eq h]
      by_cases e : w = j
      · subst j; simp
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
        ring

/-- D(n,i) uses column i+1. The sign agrees with both printed parity
conventions on the support, including at the two ends of a row. -/
def D (n i : ℕ) : ℤ := (-1:ℤ)^(wt n + i + 1) * T n (i+1)

@[simp] theorem D_zero (i : ℕ) : D 0 i = 0 := by simp [D]

theorem D_above {n i : ℕ} (h : wt n ≤ i) : D n i = 0 := by
  simp [D, T_above (show wt n < i+1 by omega)]

@[simp] theorem D_odd_zero (n : ℕ) : D (2*n+1) 0 = 0 := by
  simp [D, T_odd n 0]

theorem D_odd (n i : ℕ) : D (2*n+1) (i+1) = D n i := by
  rw [D, D, T_odd, wt_odd, show wt n+1+(i+1)+1 = wt n+i+1+2 by omega,
    pow_add, show (-1:ℤ)^2 = 1 by decide, mul_one]

theorem D_even (n i : ℕ) :
    D (2*n) i = ((i:ℤ)+1)*D n i + extra (wt n) i := by
  rw [D, D, T_even, wt_even, extra, signedChoose]
  split <;> push_cast <;> rw [pow_succ] <;> ring

theorem D_ones (w i : ℕ) : D (2^w-1) i = 0 := by
  induction w generalizing i with
  | zero => simp
  | succ w ih =>
    rw [mersenne_succ]
    cases i with
    | zero => rw [D_odd_zero]
    | succ i => rw [D_odd, ih]

theorem choose_spectral (i j : ℕ) :
    ((i:ℤ)+1)*i.choose j =
      ((j:ℤ)+1)*((i.choose j:ℤ) + i.choose (j+1)) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq i j)
  rw [Nat.choose_succ_succ] at h
  push_cast at h
  rw [h, mul_comm]

theorem D_printed {n i : ℕ} (hi : i < wt n) :
    D n i = (T n (i+1) : ℤ) * (-1:ℤ)^(wt n-(i+1)) := by
  rw [D, show wt n+i+1 = (wt n-(i+1))+((i+1)+(i+1)) by omega, pow_add,
    sign_even, mul_one, mul_comm]

end Kurkov
end SequenceProofs
