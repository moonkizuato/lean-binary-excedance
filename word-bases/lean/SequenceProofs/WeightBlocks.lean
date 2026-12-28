module

public import SequenceProofs.DyadicSum
public import SequenceProofs.SignedCoordinates

/-!
# Summing the extra term over a complete block of binary words

For words of width n the unsigned weights have multiplicities C(n,k).
The corresponding signed binomial columns instead sum to a single
Kronecker delta. This is where the cutoff in A380971 matters.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Kurkov

def indicator (a b : ℕ) : ℤ := if a = b then 1 else 0

theorem count_weight (n k : ℕ) :
    (∑ i ∈ range (2^n), indicator (wt i) k) = (n.choose k : ℤ) := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, sum_range_one, wt_zero]
    cases k <;> simp [indicator, Nat.choose_zero_succ]
  | succ n ih =>
    rw [pow_succ', split_pairs]
    simp only [wt_even, wt_odd, ih]
    cases k with
    | zero => simp [indicator]
    | succ k =>
      have he (i : ℕ) : indicator (wt i+1) (k+1) = indicator (wt i) k := by
        simp [indicator]
      simp only [he, ih, Nat.choose_succ_succ, Nat.cast_add]
      ring

private theorem count_signed (n k : ℕ) :
    (∑ i ∈ range (2^n), signedChoose (wt i) k) = indicator n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [indicator, signedChoose, Nat.choose_zero_succ]
  | succ n ih =>
    rw [pow_succ', split_pairs, ← sum_add_distrib]
    cases k with
    | zero => simp [wt_even, wt_odd, signed_left, indicator]
    | succ k =>
      have h (w : ℕ) : signedChoose w (k+1) + signedChoose (w+1) (k+1) = signedChoose w k := by
        rw [signed_step]; ring
      simp only [wt_even, wt_odd, h, ih]
      simp [indicator]

theorem signed_eigen (w k : ℕ) :
    (w:ℤ)*signedChoose w k =
      (k:ℤ)*signedChoose w k - ((k:ℤ)+1)*signedChoose w (k+1) := by
  rw [signedChoose, signedChoose, ← Nat.add_assoc, pow_succ]
  have e : (w:ℤ)*(w.choose k:ℤ) =
      (k:ℤ)*(w.choose k:ℤ) + ((k:ℤ)+1)*w.choose (k+1) := by
    apply add_left_cancel (a:=((w.choose k):ℤ))
    calc
      _ = ((w:ℤ)+1)*w.choose k := by ring
      _ = _ := by rw [choose_spectral]; ring
  calc
    _ = (-1:ℤ)^(w+k) * ((w:ℤ)*w.choose k) := by ring
    _ = _ := by rw [e]; ring

private theorem extra_as_signed (w k : ℕ) :
    extra w k = (k:ℤ)*(indicator w k - signedChoose w k) +
      ((k:ℤ)+1)*signedChoose w (k+1) := by
  rcases lt_trichotomy k w with h|rfl|h
  · rw [extra, ite_eq_left h, indicator, ite_eq_right h.ne', neg_mul, signed_eigen]
    ring
  · simp [extra, signed_diag, signed_above (Nat.lt_succ_self _), indicator]
  · rw [extra, ite_eq_right h.not_gt, indicator, ite_eq_right h.ne, signed_above h,
      signed_above (by omega : w < k+1)]
    ring

private theorem sum_extra (n k : ℕ) :
    (∑ i ∈ range (2^n), extra (wt i) k) =
      (k:ℤ)*((n.choose k : ℤ) - indicator n k) + ((k:ℤ)+1)*indicator n (k+1) := by
  simp only [extra_as_signed, sum_add_distrib, ← mul_sum, sum_sub_distrib, count_weight, count_signed]

/-- The unfiltered signed sum. The row itself is zero when wt(i) < k+1. -/
def allRows (n k : ℕ) : ℤ := ∑ i ∈ range (2^n), D i k

/-- The printed upper cutoff leaves only rows of weight exactly k+1. -/
def top (n k : ℕ) : ℤ := if wt n = k+1 then T n (k+1) else 0

def topRows (n k : ℕ) : ℤ := ∑ i ∈ range (2^n), top i k

private theorem top_odd (n k : ℕ) : top (2*n+1) k =
    if k = 0 then 0 else top n (k-1) := by
  cases k <;> simp [top, wt_odd, T_odd]

private theorem top_even (n k : ℕ) :
    top (2*n) k = ((k:ℤ)+1)*top n k + ((k:ℤ)+1)^2*indicator (wt n) (k+1) := by
  simp only [top, wt_even, T_even, indicator]
  by_cases h : wt n = k+1
  · rw [h, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_left (Nat.lt_succ_self k), Nat.choose_succ_self_right]
    push_cast
    ring
  · simp [h]

theorem allRows_next (n k : ℕ) :
    allRows (n+1) k =
      ((k:ℤ)+1)*allRows n k + (if k = 0 then 0 else allRows n (k-1)) +
        ((k:ℤ)*((n.choose k:ℤ)-indicator n k) + ((k:ℤ)+1)*indicator n (k+1)) := by
  have odd : (∑ i ∈ range (2^n), D (2*i+1) k) =
      if k = 0 then 0 else allRows n (k-1) := by
    cases k <;> simp [D_odd, allRows]
  rw [allRows, pow_succ', split_pairs, odd]
  simp only [D_even, sum_add_distrib, ← mul_sum, sum_extra]
  rw [add_right_comm]
  rfl

theorem topRows_next (n k : ℕ) :
    topRows (n+1) k = ((k:ℤ)+1)*topRows n k +
      (if k = 0 then 0 else topRows n (k-1)) + ((k:ℤ)+1)^2*n.choose (k+1) := by
  have odd : (∑ i ∈ range (2^n), top (2*i+1) k) =
      if k = 0 then 0 else topRows n (k-1) := by
    cases k <;> simp [top_odd, topRows]
  rw [topRows, pow_succ', split_pairs, odd]
  simp only [top_even, sum_add_distrib, ← mul_sum, count_weight]
  rw [add_right_comm]
  rfl

end Kurkov
end SequenceProofs
