module

public import SequenceProofs.RisingExpansion
public import SequenceProofs.Stirling

/-!
# A373183, Conjectures 7 and 8

All exponents on -1 use parity-equivalent natural numbers. In the OEIS
the signs can have negative exponents, so truncating them at zero would
give the wrong answer. The Stirling numbers inside the sums are signed.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace RisingRows

open RowPoly Polynomial

theorem split_sign {w i q : ℕ} (h : q ≤ i) (hi : i ≤ w+2) :
    (-1:ℤ)^(w+2-i) = (-1:ℤ)^(w+q) * (-1:ℤ)^(i-q) := by
  rw [← sign_sub hi, ← pow_add, show w+2+i = w+q+(i-q)+2 by omega, pow_add _ _ 2]
  simp

/-- The factor (-1)^(wt k + q) has the parity of (-1)^(wt k - q). -/
theorem a373183_conjecture8 (m k q : ℕ) (hq : 0 < q) :
    T (2^m*(2*k+1)) q =
      (-1:ℤ)^(wt k+q) * ∑ i ∈ Icc q (wt k+2), signedFirst i q * a358612 k i * (i:ℤ)^m := by
  rw [T, shifted_row, finsetSum_coeff, mul_sum]
  symm
  calc
    _ = ∑ i ∈ Icc q (wt k+2),
        (C ((-1:ℤ)^(wt k+2-i)*a358612 k i*(i:ℤ)^m) * rising i).coeff q := by
      refine sum_congr rfl ?_
      intro i hi
      rw [coeff_C_mul, rising_coeff, signedFirst, split_sign (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
      ring
    _ = _ := by
      refine sum_subset ?_ ?_
      · intro i hi
        obtain ⟨h1,h2⟩ := mem_Icc.mp hi
        exact mem_Icc.mpr ⟨hq.trans_le h1, h2⟩
      · intro i hi ho
        rw [mem_Icc] at hi ho
        rw [coeff_C_mul, rising_coeff, Nat.stirlingFirst_eq_zero_of_lt (by omega : i < q)]
        simp

theorem reverse_interval (w k : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Icc (k+1) (w+2), f i) = ∑ j ∈ Icc 1 (w+2-k), f (w+3-j) := by
  refine sum_bij' (fun i _ => w+3-i) (fun j _ => w+3-j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · intro i hi
    rw [mem_Icc] at hi
    omega
  · intro j hj
    rw [mem_Icc] at hj
    omega
  · intro i hi
    rw [mem_Icc] at hi
    rw [Nat.sub_sub_self (by omega : i ≤ w+3)]

/-- The reversed sum in Conjecture 7. Index arithmetic is grouped so
that columns beyond the row contribute the empty sum. -/
theorem a373183_conjecture7 (n k : ℕ) :
    T n k = (-1:ℤ)^(wt n+k+1) *
      ∑ i ∈ Icc 1 (wt n+2-k), signedFirst (wt n+3-i) (k+1) * a358612 n (wt n+3-i) := by
  have h := a373183_conjecture8 0 n (k+1) (Nat.succ_pos _)
  simp only [pow_zero, one_mul, T, R_odd, coeff_X_mul, mul_one] at h
  rw [T, h, reverse_interval (wt n) k, Nat.add_assoc (wt n) k 1]

end RisingRows
end SequenceProofs
