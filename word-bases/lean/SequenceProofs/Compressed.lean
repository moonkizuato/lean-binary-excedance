module

public import SequenceProofs.BitRecurrence
public import SequenceProofs.Transform

/-!
# A329369, Formula 1 and the signed inverse transform

Compress the selected mask onto its w occupied positions. The resulting
word has 2^w possible values. Its product has one factor per occupied
position, with multiplicity given by the preceding run of zeros.
This is the binary form of the classical inclusion-exclusion formula.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Compressed

open RowPoly

/-- A001511(n) in column zero, followed by the source's right-to-left
recursion T(n,k) = T(n/2,k-n%2) for k > 0. Only n > 0 is used. -/
def run (n k : ℕ) : ℕ :=
  if h : n = 0 then 0 else
  if k = 0 then valuation n + 1 else run (n/2) (k-n%2)
termination_by n
decreasing_by omega

theorem run_even {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    run (2*n) k = run n k + if k = 0 then 1 else 0 := by
  have hx : 2*n ≠ 0 := by omega
  cases k with
  | zero => rw [run, dite_eq_right hx, ite_eq_left rfl, val_even hn, run, dite_eq_right hn]; simp
  | succ k =>
    rw [run, dite_eq_right hx, ite_eq_right (Nat.succ_ne_zero _)]
    simp

theorem run_odd_zero (n : ℕ) : run (2*n+1) 0 = 1 := by
  rw [run, dite_eq_right (Nat.succ_ne_zero _), ite_eq_left rfl, val_odd]

theorem run_odd (n k : ℕ) : run (2*n+1) (k+1) = run n k := by
  rw [run, dite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _)]
  simp [show (2*n+1)/2 = n by omega]

def G (n j : ℕ) : ℕ :=
  ∏ k ∈ range (wt n), (1 + wt (j/2^k)) ^ run n k

theorem wt_nonzero {n : ℕ} (hn : n ≠ 0) : 0 < wt n := by
  rw [wt_low (Nat.pos_of_ne_zero hn)]
  exact Nat.succ_pos _

theorem G_even {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    G (2*n) j = (1 + wt j) * G n j := by
  rw [G, G, wt_even]
  simp only [run_even hn, pow_add, prod_mul_distrib]
  rw [prod_eq_single_of_mem 0 (mem_range.mpr (wt_nonzero hn))
    (f := fun k => (1 + wt (j/2^k)) ^ (if k = 0 then 1 else 0))]
  · simp [mul_comm]
  · intro k _ hk
    simp [hk]

theorem G_odd (n j : ℕ) :
    G (2*n+1) j = (1+wt j) * G n (j/2) := by
  rw [G, G, wt_odd, prod_range_succ', run_odd_zero, mul_comm]
  simp only [run_odd, pow_zero, Nat.div_one, mul_one, Nat.div_div_eq_div_mul, pow_succ']

theorem pair_sum (d : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ range (2*d), f j) = ∑ j ∈ range d, (f (2*j)+f (2*j+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2*(d+1) = 2*d+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

theorem wt_bound {j w : ℕ} (h : j < 2^w) : wt j ≤ w := by
  simpa only [wt, card_range] using card_le_card (support_subset h)

theorem evaluation (n : ℕ) (f : ℤ → ℤ) :
    evalWord n f = ∑ j ∈ range (2^wt n),
      (-1:ℤ)^(wt n - wt j) * G n j * f (1+wt j) := by
  induction n using Nat.binaryRec' generalizing f with
  | zero => simp [G]
  | bit b n hb ih =>
    cases b with
    | false =>
      have hn : n ≠ 0 := by intro h; cases hb h
      rw [Nat.bit_false, evalWord_even, ih, wt_even]
      refine sum_congr rfl ?_
      intro j _
      rw [G_even hn]
      push_cast
      ring
    | true =>
      rw [Nat.bit_true, evalWord_odd, ih, wt_odd, pow_succ', pair_sum]
      refine sum_congr rfl ?_
      intro j hj
      have hw := wt_bound (mem_range.mp hj)
      rw [G_odd, G_odd, wt_even, wt_odd, Nat.add_sub_add_right, Nat.mul_div_cancel_left _ (by decide),
        show (2*j+1)/2 = j by omega, show wt n + 1 - wt j = wt n - wt j + 1 by omega, pow_succ]
      push_cast
      rw [add_assoc (1:ℤ) (wt j) 1]
      ring

theorem compressed_sum (n : ℕ) :
    (a329369 n : ℤ) = ∑ j ∈ range (2^wt n), (-1:ℤ)^(wt n-wt j) * G n j := by
  simpa only [evalWord_one, mul_one] using evaluation n (fun _ => 1)

/-- Equality between the two sums conjectured to be equivalent.
Only the binomial coefficients are reduced modulo two. -/
theorem a329369_conjecture1 (n : ℕ) :
    (∑ j ∈ range (2^wt n), (-1:ℤ)^(wt n-wt j) *
      (↑(∏ k ∈ range (wt n), (1 + wt (j/2^k)) ^ run n k) : ℤ)) =
    ∑ k ∈ range (n+1), (-1:ℤ)^(wt n-wt k) * (n.choose k % 2 : ℕ) * (a284005 k : ℤ) :=
  (compressed_sum n).symm.trans (a329369_inverse_transform n)

end Compressed
end SequenceProofs
