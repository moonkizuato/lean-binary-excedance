module

public import SequenceProofs.Difference

/-!
# Reading an excedance word from the other end

A functional L_n acts on an arbitrary integer-valued function f. Appending
a zero changes f to X f, appending a one changes it to D f. This is dual to
the *leading* operations used for the difference table. In particular the
functions evaluated here need not have a polynomial structure in Lean.
-/

@[expose] public section

open Finset

namespace SequenceProofs

theorem support_even (n : ℕ) : support (2*n) = (support n).image Nat.succ := by
  ext i
  cases i <;> simp [Nat.testBit_add_one]

theorem support_odd (n : ℕ) :
    support (2*n+1) = insert 0 ((support n).image Nat.succ) := by
  ext i
  cases i <;> simp [Nat.testBit_add_one, Nat.mul_add_div]

@[simp] theorem zero_notMem_shift (s : Finset ℕ) : 0 ∉ s.image Nat.succ := by simp

@[simp] theorem wt_zero : wt 0 = 0 := by simp [wt]

@[simp] theorem wt_even (n : ℕ) : wt (2*n) = wt n := by
  simp only [wt, support_even, card_image_of_injective _ Nat.succ_injective]

@[simp] theorem wt_odd (n : ℕ) : wt (2*n+1) = wt n + 1 := by
  simp only [wt, support_odd, card_insert_of_notMem (zero_notMem_shift _),
    card_image_of_injective _ Nat.succ_injective]

theorem a284005_even (n : ℕ) : a284005 (2*n) = (1+wt n) * a284005 n := by
  rw [a284005_step (2*n), wt_even, Nat.mul_div_cancel_left n (by decide)]

theorem a284005_odd (n : ℕ) : a284005 (2*n+1) = (1+(wt n+1)) * a284005 n := by
  rw [a284005_step (2*n+1), wt_odd, show (2*n+1)/2 = n by omega]

theorem encode_shift (s : Finset ℕ) : encode (s.image Nat.succ) = 2 * encode s := by
  simpa only [encode_support, support_encode] using
    congrArg encode (support_even (encode s)).symm

theorem encode_shift_one (s : Finset ℕ) :
    encode (insert 0 (s.image Nat.succ)) = 2 * encode s + 1 := by
  simpa only [encode_support, support_encode] using
    congrArg encode (support_odd (encode s)).symm

theorem invert_shift (s : Finset ℕ) (f : Finset ℕ → ℤ) :
    invert (s.image Nat.succ) f = invert s (fun t => f (t.image Nat.succ)) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [invert]
  | @insert i s hi ih =>
    have h : i.succ ∉ s.image Nat.succ := by simpa
    rw [image_insert, invert_insert h, ih, invert_insert hi]
    simp only [image_insert]

/-- Signed evaluation on submasks, with a variable test function. -/
def evalWord (n : ℕ) (f : ℤ → ℤ) : ℤ :=
  invert (support n) (fun t => (a284005 (encode t) : ℤ) * f (1+t.card))

@[simp] theorem evalWord_zero (f : ℤ → ℤ) : evalWord 0 f = f 1 := by
  simp [evalWord, invert, encode]

theorem evalWord_one (n : ℕ) : evalWord n (fun _ => 1) = a329369 n := by
  rw [← a357990_first_column, a357990_eq_exactPoly]
  apply invert_congr
  intro t ht
  have h := encode_lt (ht.trans (support_subset (Nat.lt_size_self n)))
  simpa only [mul_one, support_encode] using (prefixProd_one h).symm

theorem evalWord_add (n : ℕ) (f g : ℤ → ℤ) :
    evalWord n (fun z => f z + g z) = evalWord n f + evalWord n g := by
  simp only [evalWord, invert, mul_add, sum_add_distrib]

theorem evalWord_mul (n : ℕ) (c : ℤ) (f : ℤ → ℤ) :
    evalWord n (fun z => c * f z) = c * evalWord n f := by
  unfold evalWord invert
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by dsimp only; ring

theorem evalWord_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → ℤ → ℤ) :
    evalWord n (fun z => ∑ j ∈ s, f j z) = ∑ j ∈ s, evalWord n (f j) := by
  simp only [evalWord, invert, mul_sum]
  exact sum_comm

theorem evalWord_even (n : ℕ) (f : ℤ → ℤ) :
    evalWord (2*n) f = evalWord n (fun z => z * f z) := by
  unfold evalWord
  rw [support_even, invert_shift]
  apply invert_congr
  intro t _
  simp only [encode_shift, a284005_even, wt, support_encode,
    card_image_of_injective _ Nat.succ_injective, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem evalWord_odd (n : ℕ) (f : ℤ → ℤ) :
    evalWord (2*n+1) f = evalWord n (fun z => (z+1) * f (z+1) - z * f z) := by
  unfold evalWord
  rw [support_odd, invert_insert (zero_notMem_shift _), invert_shift]
  apply invert_congr
  intro t _
  simp only [encode_shift, encode_shift_one, a284005_even, a284005_odd, wt, support_encode,
    card_insert_of_notMem (zero_notMem_shift _), card_image_of_injective _ Nat.succ_injective,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_assoc]
  ring

theorem evalWord_shift (n m : ℕ) (f : ℤ → ℤ) :
    evalWord (2^m * n) f = evalWord n (fun z => z^m * f z) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, evalWord_even, ih]
    simp only [pow_succ, mul_assoc]

/-- Column j of the interpolation problem attached to the word n. -/
def moment (n j : ℕ) : ℤ := a329369 (2^j * (2*n+1))

theorem moment_eval (n j : ℕ) :
    moment n j = evalWord n (fun z => (z+1)^(j+1) - z^(j+1)) := by
  rw [moment, ← evalWord_one, evalWord_shift, evalWord_odd]
  simp only [pow_succ', mul_one]

end SequenceProofs
