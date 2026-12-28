module

public import SequenceProofs.TaggedRows

/-!
# The polynomial recurrence in A329369 (10)

Here the odd update includes the zero parent, as in the normalized
version of Formula 9. The update at that parent fixes the first row.
Coefficients multiplying out-of-row entries are evaluated in ℚ.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Tags

open Polynomial

noncomputable def b (n j : ℕ) : ℚ[X] :=
  if j ≤ wt n then tagged n (wt n-j) else 0

theorem b_edge (n : ℕ) : b n 0 = C (a341392 n : ℚ) * X^n := by
  simp [b, tagged_edge]

@[simp] theorem b_start (j : ℕ) : b 0 (j+1) = 0 := by simp [b]

theorem b_odd (n j : ℕ) :
    b (2*n+1) (j+1) = b n (j+1) + C ((wt n:ℚ)-j+1) * b n j := by
  rcases lt_trichotomy j (wt n) with h|h|h
  · have hj : j+1 ≤ wt n := h
    have ht : wt n-(j+1) ≠ wt n := by omega
    simp only [b, wt_odd, ite_eq_left (by omega : j+1 ≤ wt n+1), ite_eq_left hj,
      ite_eq_left h.le, Nat.add_sub_add_right]
    rw [show wt n-j = wt n-(j+1)+1 by omega, tagged_odd ht, Nat.cast_sub hj, Nat.cast_succ,
      show (wt n:ℚ) - (j+1) + 2 = wt n - j + 1 by ring]
  · subst j
    simp [b, tagged_odd_first]
  · simp [b, h.not_ge, show ¬j+1 ≤ wt n by omega]

theorem b_even (n j : ℕ) :
    b (2*n) (j+1) = C ((wt n:ℚ)-j) * b (2*n+1) (j+1) := by
  rcases lt_trichotomy j (wt n) with h|h|h
  · have hn : n ≠ 0 := by intro he; simp [he] at h
    have hj : j+1 ≤ wt n := h
    have ht : wt n-(j+1) ≠ wt n := by omega
    simp only [b, wt_even, wt_odd, ite_eq_left hj, ite_eq_left (by omega : j+1 ≤ wt n+1),
      Nat.add_sub_add_right]
    rw [show wt n-j = wt n-(j+1)+1 by omega, tagged_even hn ht, tagged_odd ht,
      Nat.cast_sub hj, Nat.cast_succ, show (wt n:ℚ)-(j+1)+1 = wt n-j by ring]
  · subst j
    simp [b]
  · simp [b, h.not_ge, show ¬j+1 ≤ wt n by omega]

structure TagRules (a : ℕ → ℕ → ℚ[X]) : Prop where
  edge : ∀ n, a n 0 = C (a341392 n : ℚ) * X^n
  start : ∀ j, a 0 (j+1) = 0
  odd : ∀ n j, a (2*n+1) (j+1) = a n (j+1) + C ((wt n:ℚ)-j+1) * a n j
  even : ∀ n j, 0 < n → a (2*n) (j+1) = C ((wt n:ℚ)-j) * a (2*n+1) (j+1)

theorem b_rules : TagRules b := ⟨b_edge, b_start, b_odd, fun n j _ => b_even n j⟩

theorem b_unique {a : ℕ → ℕ → ℚ[X]} (ha : TagRules a) : a = b := by
  funext n j
  induction n using Nat.binaryRec' generalizing j with
  | zero =>
    cases j with
    | zero => rw [ha.edge, b_edge]
    | succ j => rw [ha.start, b_start]
  | bit digit n hb ih =>
    cases j with
    | zero => rw [ha.edge, b_edge]
    | succ j =>
      cases digit with
      | false =>
        have hn : 0 < n := Nat.pos_of_ne_zero (by intro e; cases hb e)
        rw [Nat.bit_false, ha.even n j hn, b_even, ha.odd, b_odd, ih, ih]
      | true => rw [Nat.bit_true, ha.odd, b_odd, ih, ih]

/-- The exponents are the successive prefix values. -/
def exponent (n : ℕ) : ℕ → ℕ := pref n.size n

theorem exponent_strict (n : ℕ) : StrictMonoOn (exponent n) (range (n.size+1) : Set ℕ) := by
  intro i hi j hj hij
  have hj' := mem_range_succ_iff.mp (show j ∈ range (n.size+1) from hj)
  have hn : 0 < n := Nat.size_pos.mp (by omega)
  have step (k : ℕ) (hk : k < n.size) : exponent n k < exponent n (k+1) := by
    have hp : 0 < exponent n (k+1) := by
      apply Nat.div_pos
      · exact Nat.lt_size.mp (by omega)
      · exact Nat.two_pow_pos _
    have hh : exponent n (k+1)/2 = exponent n k := pref_half hk n
    omega
  have hlt : ∀ l, i < l → l ≤ n.size → exponent n i < exponent n l := by
    intro l
    induction l with
    | zero => omega
    | succ l ih =>
      intro hil hl
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hil) with h|h
      · exact (ih h (by omega)).trans (step l hl)
      · subst l
        exact step _ hl
  exact hlt j hij hj'

theorem b_expansion (n : ℕ) :
    b n (wt n) = ∑ k ∈ range (z n+1), C (c n k) * X^(exponent n k) := by
  rw [b, ite_eq_left (le_refl _), Nat.sub_self, tagged]
  symm
  change (∑ k ∈ range (z n+1), C (c n k) * X^(exponent n k)) =
    ∑ k ∈ range (n.size+1), C (c n k) * X^(exponent n k)
  refine sum_subset (range_mono (Nat.succ_le_succ (Nat.sub_le _ _))) ?_
  intro k _ hk
  rw [mem_range] at hk
  rw [c_vanish (by omega : z n < k), map_zero, zero_mul]

theorem b_coeff {n k : ℕ} (hk : k ≤ z n) :
    (b n (wt n)).coeff (exponent n k) = c n k := by
  have h := exponent_strict n
  rw [b_expansion, finsetSum_coeff, sum_eq_single_of_mem k (mem_range_succ_iff.mpr hk)]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  intro i hi hn
  have hm {j : ℕ} (hj : j ≤ z n) : j ∈ (range (n.size+1) : Set ℕ) :=
    mem_range_succ_iff.mpr (hj.trans (Nat.sub_le _ _))
  have he : exponent n k ≠ exponent n i := fun e =>
    hn (h.injOn (hm (mem_range_succ_iff.mp hi)) (hm hk) e.symm)
  rw [coeff_C_mul_X_pow, ite_eq_right he]

theorem b_support (n : ℕ) :
    (b n (wt n)).support = (range (z n+1)).image (exponent n) := by
  ext j
  rw [Polynomial.mem_support_iff, mem_image]
  constructor
  · intro hj
    by_contra h
    apply hj
    rw [b_expansion, finsetSum_coeff]
    refine sum_eq_zero ?_
    intro i hi
    rw [coeff_C_mul_X_pow, ite_eq_right (show j ≠ exponent n i from fun e => h ⟨i,hi,e.symm⟩)]
  · rintro ⟨k,hk,rfl⟩
    have hl := mem_range_succ_iff.mp hk
    rw [b_coeff hl]
    exact (c_positive hl).ne'

/-- The coefficients in increasing order of nonzero powers, together
with their recurrence and total. -/
theorem a329369_conjecture10 (n : ℕ) :
    (b n (wt n)).support = (range (z n+1)).image (exponent n) ∧
    StrictMonoOn (exponent n) (range (z n+1) : Set ℕ) ∧
    (∀ k ≤ z n, (b n (wt n)).coeff (exponent n k) = c n k ∧ 0 < c n k) ∧
    (a329369 n : ℚ) = (∑ k ∈ Icc 0 (z n), c n k) ∧
    (0 < n → ∀ k, c n k = prefixFactor n k *
      ∑ j ∈ Icc (k + z (low n) - z n) (z (low n)), c (low n) j) := by
  refine ⟨b_support n, ?_, fun _ h => ⟨b_coeff h, c_positive h⟩, c_total n,
    fun hn k => c_recurrence hn k⟩
  exact (exponent_strict n).mono (show (range (z n+1) : Set ℕ) ⊆ (range (n.size+1) : Set ℕ) from
    fun _ h => range_mono (Nat.succ_le_succ (Nat.sub_le _ _)) h)

end Tags
end SequenceProofs
