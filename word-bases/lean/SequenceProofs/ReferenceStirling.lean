module

public import SequenceProofs.FirstRange

/-!
# The all-ones identity accompanying the two A380971 conjectures

At each appended zero the reversed top cell is reset to 1. This removes
r at coordinate r. Propagating each such correction to coordinate zero
gives the sum of Stirling numbers in A380944.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Kurkov

def kernel (t j : ℕ) : ℤ := (j.factorial:ℤ) * Nat.stirlingSecond (t+1) (j+1)

@[simp] theorem kernel_first (t : ℕ) : kernel t 0 = 1 := by
  simp [kernel, Nat.stirlingSecond_one_right]

theorem kernel_above {t j : ℕ} (h : t < j) : kernel t j = 0 := by
  rw [kernel, Nat.stirlingSecond_eq_zero_of_lt (by omega : t+1 < j+1)]
  simp

private theorem kernel_next (t j : ℕ) :
    kernel (t+1) (j+1) = ((j:ℤ)+2)*kernel t (j+1) + ((j:ℤ)+1)*kernel t j := by
  unfold kernel
  rw [Nat.stirlingSecond_succ_succ (t+1) (j+1), Nat.factorial_succ]
  push_cast
  ring

def smooth (t : ℕ) (v : ℕ → ℤ) : ℤ := ∑ j ∈ range (t+1), kernel t j * v j

private theorem smooth_step (t : ℕ) (v : ℕ → ℤ) :
    smooth (t+1) v = smooth t (fun j => ((j:ℤ)+1)*(v j + v (j+1))) := by
  let d := fun j : ℕ => kernel t j * (j+1 : ℤ) * v j
  let e := fun j : ℕ => kernel t j * (j+1 : ℤ) * v (j+1)
  have h : smooth t (fun j => ((j:ℤ)+1)*(v j + v (j+1))) =
      (∑ j ∈ range (t+1), d j) + ∑ j ∈ range (t+1), e j := by
    rw [smooth, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold d e; ring
  have hd : (∑ j ∈ range (t+1), d j) = ∑ j ∈ range (t+1+1), d j := by
    rw [sum_range_succ d (t+1)]
    simp [d, kernel_above (Nat.lt_succ_self _)]
  rw [h, hd, smooth, sum_range_succ', sum_range_succ' d, add_right_comm _ (d 0),
    ← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) ?_
  · intro j _
    rw [kernel_next]
    unfold d e
    push_cast
    ring
  · simp [d]

private theorem smooth_choose (t r : ℕ) :
    smooth t (fun i => (r.choose i:ℤ)) = ((r:ℤ)+1)^t := by
  induction t with
  | zero => simp [smooth]
  | succ t ih =>
    rw [smooth_step, pow_succ', ← ih]
    simp only [smooth, mul_sum]
    refine sum_congr rfl ?_
    intro j _
    rw [← choose_spectral]
    ring

private theorem smooth_spike (t r : ℕ) :
    smooth t (fun i => if i = r then (r:ℤ) else 0) = kernel t r * r := by
  by_cases h : r ≤ t
  · simp [smooth, mul_ite, h]
  · rw [kernel_above (lt_of_not_ge h)]
    simp [smooth, mul_ite, h]

private theorem smooth_reference (m t r : ℕ) :
    smooth t (reference m r) =
      ((r:ℤ)+1)^(t+m) - (r:ℤ)*r.factorial *
        ∑ i ∈ range m, (Nat.stirlingSecond (t+i+1) (r+1) : ℤ) := by
  induction m generalizing t with
  | zero =>
    rw [show reference 0 r = fun i => (r.choose i : ℤ) from funext (reference_zero r)]
    simp [smooth_choose]
  | succ m ih =>
    have h : smooth t (reference (m+1) r) =
        smooth (t+1) (reference m r) - kernel t r * r := by
      rw [smooth_step, ← smooth_spike]
      simp only [smooth, ← sum_sub_distrib, reference_next, mul_sub]
    rw [h, ih, sum_range_succ', Nat.add_zero, show t+1+m = t+(m+1) by omega, kernel]
    have he : (∑ i ∈ range m, (Nat.stirlingSecond (t+(i+1)+1) (r+1) : ℤ)) =
        ∑ i ∈ range m, (Nat.stirlingSecond (t+1+i+1) (r+1) : ℤ) := by
      refine sum_congr rfl ?_
      intro i _
      rw [show t+(i+1)+1 = t+1+i+1 by omega]
    rw [he]
    ring

private theorem sum_cut (m r : ℕ) :
    (∑ i ∈ range m, (Nat.stirlingSecond (0+i+1) (r+1) : ℤ)) =
      ∑ i ∈ range (m-r), (Nat.stirlingSecond (r+1+i) (r+1) : ℤ) := by
  by_cases h : r ≤ m
  · have hz : (∑ i ∈ range r, (Nat.stirlingSecond (0+i+1) (r+1) : ℤ)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : 0+i+1 < r+1), Nat.cast_zero]
    conv_lhs => rw [← Nat.add_sub_of_le h, sum_range_add, hz, zero_add]
    refine sum_congr rfl ?_
    intro i _
    rw [show 0+(r+i)+1 = r+1+i by omega]
  · rw [Nat.sub_eq_zero_of_le (by omega : m ≤ r), range_zero, sum_empty]
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : 0+i+1 < r+1), Nat.cast_zero]

/-- The empty sum convention gives zero summands when m ≤ r. -/
theorem a380944_all_ones (m r : ℕ) :
    a380944 (2^m*(2^r-1)) =
      ((r:ℤ)+1)^m - (r:ℤ)*r.factorial *
        ∑ i ∈ range (m-r), (Nat.stirlingSecond (r+1+i) (r+1) : ℤ) := by
  have h := smooth_reference m 0 r
  rw [sum_cut, smooth, sum_range_one, kernel_first, one_mul, reference, V_first,
    Nat.zero_add] at h
  exact h

end Kurkov
end SequenceProofs
