module

public import SequenceProofs.SpliceGap

/-!
# How small can the determinant be?

A nonzero minor involving the last occupied column must exist.
Consequently the largest binary weight of the two inputs gives
a factorial lower bound. At weights at most one an exact evaluation
classifies every pair attaining the global minimum.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Mirror

open Tags

theorem gap_comm (x y : ℕ) : gapDet x y = gapDet y x := by
  rw [gapDet, gapDet, splice_comm x y, mul_comm]

private theorem last_separates {x y : ℕ} (h : x ≠ y) (hw : wt y ≤ wt x) :
    ∃ i, i < wt x ∧ row y i * row x (wt x) ≠ row y (wt x) * row x i := by
  by_contra hn
  apply h.symm
  have hpos : 0 < row x (wt x) := by rw [row_last_eq]; exact edge_pos _
  apply recover (b:=row y (wt x)) hpos
  intro i
  rcases lt_trichotomy i (wt x) with hi|hi|hi
  · rw [mul_comm]
    exact by_contra fun hne => hn ⟨i, hi, hne⟩
  · rw [hi, mul_comm]
  · rw [row_vanish hi, row_vanish (hw.trans_lt hi), mul_zero, mul_zero]

private theorem gap_last_bound {x y : ℕ} (h : x ≠ y) (hw : wt y ≤ wt x) :
    (scale (wt x) : ℤ) ≤ gapDet x y := by
  obtain ⟨i, hi, hn⟩ := last_separates h hw
  rw [gap_comm]
  apply le_trans _ (weighted_bound hi hn)
  exact le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast scale_pos i)

theorem gap_factorial {x y : ℕ} (h : x ≠ y) :
    let r := max (wt x) (wt y)
    (r.factorial : ℤ)*(r+1).factorial ≤ gapDet x y := by
  change (↑((max (wt x) (wt y)).factorial) : ℤ) *
    (max (wt x) (wt y)+1).factorial ≤ gapDet x y
  rw [← Nat.cast_mul]
  rcases le_total (wt x) (wt y) with hxy|hyx
  · rw [max_eq_right hxy, gap_comm]
    exact gap_last_bound h.symm hxy
  · rw [max_eq_left hyx]
    exact gap_last_bound h hyx

private theorem scale_big {j : ℕ} (hj : 2 ≤ j) : 12 ≤ scale j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  rw [scale_step]
  have h := Nat.mul_le_mul (show 2 ≤ k+1 by omega) (show 3 ≤ k+2 by omega)
  exact Nat.mul_le_mul h (scale_ge_two (by omega : 0 < k))

private theorem weight_small {x y : ℕ} (h : gapDet x y = 2) : wt x ≤ 1 ∧ wt y ≤ 1 := by
  have hn : x ≠ y := by
    rintro rfl
    rw [gapDet, pow_two, sub_self] at h
    omega
  have he : (scale (max (wt x) (wt y)) : ℤ) ≤ gapDet x y := by
    rw [scale, Nat.cast_mul]
    exact gap_factorial hn
  by_contra hz
  have hi := scale_big (by omega : 2 ≤ max (wt x) (wt y))
  omega

private theorem light_gap {x y : ℕ} (hx : wt x ≤ 1) (hy : wt y ≤ 1) :
    gapDet x y =
      2 * ((row x 0:ℤ)*row y 1 - (row x 1:ℤ)*row y 0)^2 := by
  let b := max 1 (max x.size y.size)
  have hb : 1 ≤ b := le_max_left _ _
  rw [splice_squares (show x.size ≤ b by unfold b; omega)
    (show y.size ≤ b by unfold b; omega), sum_eq_single_of_mem 1
    (mem_range_succ_iff.mpr hb), sum_range_one, minorTerm, scale_zero,
    show scale 1 = 2 by rfl, Nat.cast_one, one_mul, Nat.cast_ofNat]
  intro j _ hj
  by_cases hz : j = 0
  · simp [hz]
  apply sum_eq_zero
  intro i _
  rw [minorTerm, row_vanish (by omega : wt x < j), row_vanish (by omega : wt y < j)]
  simp

private theorem light_row {n : ℕ} (hn : wt n ≤ 1) :
    row n 1 = n ∧ (0 < n → row n 0 + 1 = 2*n) ∧ (1 < n → n%2 = 0) := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit bit n hb ih =>
    cases bit with
    | false =>
      have h : 0 < n := Nat.pos_of_ne_zero (by intro hz; cases hb hz)
      rw [Nat.bit_false, wt_even] at hn
      obtain ⟨h1,h0,_⟩ := ih hn
      rw [Nat.bit_false, row_even, row_even, row_vanish (by omega : wt n < 2), h1]
      have he := h0 h
      simp only [mul_zero, add_zero, one_mul, Nat.zero_add, Nat.mul_mod_right]
      exact ⟨trivial, fun _ => by omega, fun _ => trivial⟩
    | true =>
      rw [Nat.bit_true, wt_odd] at hn
      have hz : n = 0 := by
        by_contra he
        have := wt_pos (Nat.pos_of_ne_zero he)
        omega
      rw [Nat.bit_true, hz]
      decide

private theorem gap_two_linear {t : ℤ} (he : 2*t^2 = 2) : t = 1 ∨ t = -1 := by
  have hs : t^2 = 1 := by omega
  have h : (t-1)*(t+1) = 0 := by
    rw [show (t-1)*(t+1) = t^2-1 by ring, hs, sub_self]
  rcases mul_eq_zero.mp h with h|h <;> omega

private theorem gap_two_ascending {x y : ℕ} (hxy : x < y) :
    gapDet x y = 2 ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := weight_small h
    obtain ⟨hx1,hx0,hxe⟩ := light_row hx
    obtain ⟨hy1,hy0,hye⟩ := light_row hy
    rw [light_gap hx hy, hx1, hy1] at h
    have hg := gap_two_linear h
    by_cases hz : x = 0
    · subst x
      simp at hg
      omega
    · have ex : (row x 0:ℤ) = 2*x-1 := by have := hx0 (by omega); omega
      have ey : (row y 0:ℤ) = 2*y-1 := by have := hy0 (by omega); omega
      rw [ex, ey, show (2*(x:ℤ)-1)*y-x*(2*(y:ℤ)-1) = x-y by ring] at hg
      omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [light_gap (by decide) (by decide)]; decide
    · rw [light_gap (by decide) (by decide)]; decide

/-- Up to order the only distinct pairs with determinant two are
(0,1) and (1,2). Both actually occur. -/
theorem gap_two_iff (x y : ℕ) :
    gapDet x y = 2 ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨
      (y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 2) := by
  rcases lt_trichotomy x y with h|rfl|h
  · rw [gap_two_ascending h]; omega
  · rw [gapDet, pow_two, sub_self]; omega
  · rw [gap_comm, gap_two_ascending h]; omega

end Mirror
end SequenceProofs
