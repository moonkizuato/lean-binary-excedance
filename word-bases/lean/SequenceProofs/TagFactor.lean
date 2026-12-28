module

public import SequenceProofs.AdjointRows
public import SequenceProofs.Concatenation

/-!
# A prefix factorization for A329369 (10)

Each coefficient factors into a product computed from the prefix through
the next bit and a single A379817 entry from the remaining suffix.
The width of that suffix must be retained when taking its dual.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Tags

open Mirror RowPoly

def edgeTerm (p y : ℕ) : ℕ := a284005 p * (wt p).factorial * row y (wt p)

/-- The surviving contribution of one edge seed in closed form. -/
theorem travel_edge (w n p : ℕ) :
    travel w n (seed p) 0 = edgeTerm p (dualBits w n) := by
  rw [travel_pair (le_max_left w (wt p)), pairing,
    sum_eq_single_of_mem (wt p) (mem_range_succ_iff.mpr (le_max_right _ _))]
  · rw [edgeTerm, seed, ite_eq_left rfl, scale, ← row_last_eq, ← row_last]
    ring
  · intro i _ hi
    simp [seed, hi]

theorem mass_closed {n k : ℕ} (hk : k ≤ n.size) :
    mass n k = edgeTerm (pref n.size n k) (dualBits (n.size-k) n) := by
  rw [mass, flow, ite_eq_left hk, travel_edge]

/-- The common factor for every binary word beginning with q. -/
def unitFactor (q : ℕ) : ℕ := a284005 (q/2) * (wt q).factorial

theorem unit_pos (q : ℕ) : 0 < unitFactor q := by
  rw [unitFactor, ← row_last, row_last_eq]
  exact Nat.mul_pos (Nat.mul_pos (edge_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

theorem edge_drop (q y : ℕ) (hq : 0 < q) :
    edgeTerm (q/2) (2*y + (1 - q%2)) =
      edgeTerm q y + unitFactor q * row y (wt q - 1) := by
  obtain ⟨p, rfl|rfl⟩ : ∃ p, q = 2*p ∨ q = 2*p+1 := ⟨q/2, by omega⟩
  · have hp := wt_pos (n:=p) (by omega)
    obtain ⟨i, hi⟩ : ∃ i, wt p = i+1 := ⟨wt p - 1, by omega⟩
    simp only [edgeTerm, unitFactor, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.mul_mod_right, Nat.sub_zero, a284005_even, wt_even, hi, Nat.add_sub_cancel,
      row_odd_succ]
    ring
  · simp only [edgeTerm, unitFactor, Nat.mul_add_div (by decide : 0 < 2),
      Nat.mul_add_mod, show 1 / 2 = 0 by decide, show 1 % 2 = 1 by decide,
      Nat.sub_self, Nat.add_zero, a284005_odd, wt_odd, Nat.add_sub_cancel,
      row_even, Nat.factorial_succ]
    ring

theorem prefix_ne_zero {n k : ℕ} (hk : k < n.size) :
    0 < pref n.size n (k+1) := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h : n < 2^(n.size-(k+1)) :=
    (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hz
  have := Nat.size_le.mpr h
  omega

theorem coefficient_cut {n k : ℕ} (hk : k < n.size) :
    c n k =
      (unitFactor (pref n.size n (k+1)) : ℚ) *
        row (dualBits (n.size-(k+1)) n) (wt (pref n.size n (k+1)) - 1) := by
  have h := edge_drop (pref n.size n (k+1)) (dualBits (n.size-(k+1)) n)
    (prefix_ne_zero hk)
  rw [pref_half hk] at h
  have hd : dualBits (n.size-k) n =
      2 * dualBits (n.size-(k+1)) n + (1 - pref n.size n (k+1)%2) := by
    conv_lhs => rw [show n.size-k = n.size-(k+1)+1 by omega, dual_succ]
    rfl
  rw [c, mass_closed hk.le, mass_closed hk, hd, h, Nat.cast_add, Nat.cast_mul,
    add_sub_cancel_left]

/-- Express any cut by a nonempty prefix q followed by w bits of t. -/
theorem coefficient_suffix {q w t : ℕ} (hq : 0 < q) (ht : t < 2^w) :
    c (2^w*q+t) (q.size-1) =
      (unitFactor q : ℚ) * row (dualBits w t) (wt q - 1) := by
  have hs := concat_size hq ht
  have hpos := (wt_pos hq).trans_le (wt_le_size q)
  have h1 : q.size-1+1 = q.size := by omega
  rw [coefficient_cut (by omega : q.size-1 < (2^w*q+t).size), h1, hs, pref,
    Nat.add_sub_cancel_left, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt ht, add_zero, dual_pad]

theorem b_coeff_extended {n k : ℕ} (hk : k ≤ n.size) :
    (b n (wt n)).coeff (exponent n k) = c n k := by
  by_cases he : k ≤ z n
  · exact b_coeff he
  rw [c_vanish (lt_of_not_ge he)]
  by_contra hn
  have hm := Polynomial.mem_support_iff.mpr hn
  rw [b_support] at hm
  obtain ⟨i, hi, eq⟩ := mem_image.mp hm
  have hi' : i ≤ z n := mem_range_succ_iff.mp hi
  have hii : i ≤ n.size := hi'.trans (Nat.sub_le _ _)
  have h := (exponent_strict n).injOn
    (show i ∈ (range (n.size+1) : Set ℕ) from mem_range_succ_iff.mpr hii)
    (show k ∈ (range (n.size+1) : Set ℕ) from mem_range_succ_iff.mpr hk) eq
  omega

/-- Main formula, using the actual tagged polynomial and the independently
defined interpolation table. The exponent q/2 omits the next bit of q. -/
theorem a329369_a379817_factor {q w t : ℕ} (hq : 0 < q) (ht : t < 2^w) :
    (b (2^w*q+t) (wt (2^w*q+t))).coeff (q/2) =
      (a284005 (q/2) : ℚ) * (wt q).factorial * a379817 (dualBits w t) (wt q-1) := by
  have hs := concat_size hq ht
  have hp := (wt_pos hq).trans_le (wt_le_size q)
  have he : exponent (2^w*q+t) (q.size-1) = q/2 := by
    rw [exponent, ← pref_half (by omega : q.size-1 < (2^w*q+t).size),
      show q.size-1+1 = q.size by omega, hs, pref, Nat.add_sub_cancel_left,
      Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt ht, add_zero]
  have hc := b_coeff_extended (by omega : q.size-1 ≤ (2^w*q+t).size)
  rw [he, coefficient_suffix hq ht, unitFactor, Nat.cast_mul] at hc
  rw [hc, a379817_eq_row]

end Tags
end SequenceProofs
