module

public import SequenceProofs.ShiftedTriangle

/-!
# Exact validity of the first printed formula of A380971

For every positive shift the missing one in the reference word
changes the value strictly, regardless of the prefix.
-/

@[expose] public section

namespace SequenceProofs
namespace Kurkov

def reference (m r j : ℕ) : ℤ := V (2^m * (2^r-1)) j

theorem reference_zero (r j : ℕ) : reference 0 r j = (r.choose j : ℤ) := by
  rw [reference, pow_zero, one_mul, V_ones]

private theorem reference_top (m r : ℕ) : reference m r r = 1 := by
  have h := V_top (2^m * (2^r-1))
  rw [wt_zeros, wt_mersenne] at h
  exact h

theorem reference_next (m r j : ℕ) :
    reference (m+1) r j =
      ((j:ℤ)+1)*(reference m r j + reference m r (j+1)) -
        (if j = r then (r:ℤ) else 0) := by
  rw [reference, pow_succ', mul_assoc, V_even, wt_zeros, wt_mersenne]
  rfl

theorem reference_growth (m r j : ℕ) (hj : j ≤ r+1) :
    reference m r j ≤ reference m (r+1) j ∧
      (0 < m ∨ 0 < j → reference m r j < reference m (r+1) j) := by
  induction m generalizing j with
  | zero =>
    rw [reference_zero, reference_zero]
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ, Nat.cast_add]
      have h : (0:ℤ) < r.choose j := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      exact ⟨(lt_add_of_pos_left _ h).le, fun _ => lt_add_of_pos_left _ h⟩
  | succ m ih =>
    suffices h : reference (m+1) r j < reference (m+1) (r+1) j from ⟨h.le, fun _ => h⟩
    rcases lt_or_eq_of_le hj with hj|hj
    · have a := (ih j hj.le).1
      have b := (ih (j+1) (by omega)).2 (Or.inr (Nat.succ_pos _))
      have c := mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt a b)
        (by omega : (0:ℤ) < (j:ℤ)+1)
      rw [reference_next, reference_next, ite_eq_right hj.ne, sub_zero]
      exact lt_of_le_of_lt (sub_le_self _ (by split <;> omega)) c
    · subst j
      rw [reference_top, reference, V_above (by rw [wt_zeros, wt_mersenne]; omega :
        wt (2^(m+1)*(2^r-1)) < r+1)]
      decide

def firstPrinted (m k : ℕ) : ℤ :=
  a380944 (2^m*(2^wt k-1)) + signedSum m k

theorem first_underestimate (m k : ℕ) (hm : 0 < m) :
    firstPrinted m k < a380944 (2^m*(2*k+1)) := by
  have h := (reference_growth m (wt k) 0 (Nat.zero_le _)).2 (Or.inl hm)
  simp only [reference, V_first] at h
  rw [firstPrinted, a380971_first_corrected]
  exact add_lt_add_left h _

theorem a380971_first_iff (m k : ℕ) :
    a380944 (2^m*(2*k+1)) = firstPrinted m k ↔ m = 0 := by
  constructor
  · intro he
    by_contra hn
    exact (first_underestimate m k (Nat.pos_of_ne_zero hn)).ne he.symm
  · rintro rfl
    rw [a380971_first_corrected, firstPrinted, pow_zero, one_mul, one_mul,
      ← V_first, ← V_first (2^wt k-1), V_ones, V_ones, Nat.choose_zero_right,
      Nat.choose_zero_right]

theorem first_witness :
    a380944 (2^1*(2*1+1)) = 3 ∧ firstPrinted 1 1 = 2 := by decide

end Kurkov
end SequenceProofs
