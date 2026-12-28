module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

/-!
# Binary words and the prefix product

A word is a finite set of positions, numbered from the least significant bit.
An explicit width allows us to distinguish leading zeros in the polynomial
identities. The special value at 1 will be independent of these zeros.
-/

@[expose] public section

open Finset

namespace SequenceProofs

/-- Positions of the ones of a natural number, with bit 0 on the right. -/
def support (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

/-- Encode a set of bit positions as a natural number. -/
def encode (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2 ^ i

/-- Binary weight, A000120. -/
def wt (n : ℕ) : ℕ := (support n).card

@[simp] theorem support_zero : support 0 = ∅ := by simp [support]

@[simp] theorem mem_support {i n : ℕ} : i ∈ support n ↔ n.testBit i = true := by
  simp [support]

theorem mem_support_iff {i n : ℕ} : i ∈ support n ↔ n / 2 ^ i % 2 = 1 := by
  simp [Nat.testBit_eq_decide_div_mod_eq]

@[simp] theorem support_encode (s : Finset ℕ) : support (encode s) = s :=
  toFinset_bitIndices_sum_two_pow s

@[simp] theorem encode_support (n : ℕ) : encode (support n) = n :=
  sum_toFinset_bitIndices_two_pow n

theorem encode_mono {s t : Finset ℕ} (h : s ⊆ t) : encode s ≤ encode t :=
  sum_le_sum_of_subset h

theorem support_subset {n w : ℕ} (h : n < 2 ^ w) : support n ⊆ range w := by
  intro i hi
  exact mem_range.mpr (lt_of_lt_of_le (Nat.lt_size.mpr
    (Nat.ge_two_pow_of_testBit (mem_support.mp hi))) (Nat.size_le.mpr h))

theorem support_insert {n i : ℕ} (h : i ∉ support n) :
    support (n + 2 ^ i) = insert i (support n) := by
  have he : encode (insert i (support n)) = n + 2 ^ i := by
    rw [encode, sum_insert h, ← encode, encode_support, add_comm]
  exact he ▸ support_encode _

theorem top_support {n w : ℕ} (h : n < 2 ^ w) :
    support (2 ^ w + n) = insert w (support n) := by
  rw [add_comm]
  exact support_insert (notMem_mono (support_subset h) (by simp))

theorem size_of_pos {n : ℕ} (h : 0 < n) : n.size = Nat.log 2 n + 1 := by
  exact le_antisymm (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) _))
    (Nat.lt_size.mpr (Nat.pow_log_le_self 2 h.ne'))

theorem low_lt {n : ℕ} (h : 0 < n) : n - 2 ^ Nat.log 2 n < 2 ^ Nat.log 2 n := by
  have hn := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  rw [pow_succ] at hn
  have := Nat.pow_log_le_self 2 h.ne'
  omega

theorem low_decomp {n : ℕ} (h : 0 < n) :
    2 ^ Nat.log 2 n + (n - 2 ^ Nat.log 2 n) = n :=
  Nat.add_sub_of_le (Nat.pow_log_le_self 2 h.ne')

theorem support_decomp {n : ℕ} (h : 0 < n) :
    support n = insert (Nat.log 2 n) (support (n - 2 ^ Nat.log 2 n)) := by
  simpa only [low_decomp h] using top_support (low_lt h)

/-- A284005, specified by its defining recurrence and the initial values 1, 2. -/
def a284005 (n : ℕ) : ℕ :=
  if h : n = 0 then 1 else (1 + wt n) * a284005 (n / 2)
termination_by n
decreasing_by omega

@[simp] theorem a284005_zero : a284005 0 = 1 := by rw [a284005, dite_eq_left rfl]

theorem a284005_step (n : ℕ) : a284005 n = (1 + wt n) * a284005 (n / 2) := by
  by_cases h : n = 0
  · simp [h, wt]
  · rw [a284005, dite_eq_right h]

@[simp] theorem a284005_one : a284005 1 = 2 := by
  rw [a284005_step]
  simp [wt, support]

/-- Number of ones in the prefix left after removing the last `i` bits. -/
def height (s : Finset ℕ) (i : ℕ) : ℕ := (s.filter (i ≤ ·)).card

@[simp] theorem height_zero (s : Finset ℕ) : height s 0 = s.card := by
  simp [height]

theorem height_high {s : Finset ℕ} {w i : ℕ} (hs : s ⊆ range w) (hi : w ≤ i) :
    height s i = 0 := by
  have he : s.filter (i ≤ ·) = ∅ := by
    ext j
    simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨hj,hij⟩
    exact (mem_range.mp (hs hj)).not_ge (hi.trans hij)
  simp [height, he]

theorem height_insert {s : Finset ℕ} {w i : ℕ} (hw : w ∉ s) (hi : i ≤ w) :
    height (insert w s) i = height s i + 1 := by
  simp [height, filter_insert, hi, hw]

theorem height_succ (n i : ℕ) :
    height (support n) (i + 1) = height (support (n / 2)) i := by
  unfold height
  symm
  refine card_bij' (fun j _ => j + 1) (fun j _ => j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    simpa [Nat.testBit_add_one] using hj
  · intro j hj
    obtain ⟨hj, hij⟩ := mem_filter.mp hj
    obtain _ | j := j
    · omega
    · simpa [Nat.testBit_add_one] using
        (show j + 1 ∈ support n ∧ i + 1 ≤ j + 1 from ⟨hj,hij⟩)
  · intros; omega
  · intro j hj
    have := (mem_filter.mp hj).2
    omega

/-- Deform the prefix product by replacing the constant 1 by an integer z. -/
def prefixProd (w : ℕ) (s : Finset ℕ) (z : ℤ) : ℤ :=
  ∏ i ∈ range w, (z + height s i)

theorem prefixProd_succ (w n : ℕ) (z : ℤ) :
    prefixProd (w+1) (support n) z =
      (z + wt n) * prefixProd w (support (n/2)) z := by
  unfold prefixProd
  rw [prod_range_succ', mul_comm]
  simp only [height_succ, height_zero, wt]

theorem prefixProd_one {n w : ℕ} (h : n < 2 ^ w) :
    prefixProd w (support n) 1 = a284005 n := by
  induction w generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, prefixProd]
  | succ w ih =>
    rw [pow_succ] at h
    rw [prefixProd_succ, ih (by omega), a284005_step n]
    simp

theorem prefixProd_pad {s : Finset ℕ} {w : ℕ} (hs : s ⊆ range w) (z : ℤ) :
    prefixProd (w+1) s z = z * prefixProd w s z := by
  simp only [prefixProd, prod_range_succ, height_high hs (le_refl w), Nat.cast_zero, add_zero, mul_comm z]

theorem prefixProd_top {s : Finset ℕ} {w : ℕ} (hs : s ⊆ range w) (z : ℤ) :
    prefixProd (w+1) (insert w s) z = (z+1) * prefixProd w s (z+1) := by
  have hw := notMem_mono hs (show w ∉ range w by simp)
  unfold prefixProd
  rw [prod_range_succ, height_insert hw (le_refl w), height_high hs (le_refl w)]
  simp only [Nat.cast_zero, Nat.cast_succ, zero_add]
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [height_insert hw (mem_range.mp hi).le, Nat.cast_succ]
  ring

end SequenceProofs
