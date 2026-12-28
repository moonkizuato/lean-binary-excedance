module

public import SequenceProofs.LevelTriangle
public import SequenceProofs.PowerDifferences

/-!
# A common polynomial identity for two binary-block conjectures

P(s,k) is triangular under the operator δ. Its subdiagonal terms
match the recurrence for the backward differences of integer powers.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Blocks

open RowPoly Polynomial

theorem delta_affine (a b : ℤ) (p r : ℤ[X]) :
    delta (C a * p + (X + C b) * r) =
      C a * delta p + (X + C b + 1) * delta r + X * r := by
  simp only [delta, add_comp, mul_comp, C_comp, X_comp]
  ring

theorem P_step (s k : ℕ) :
    P (s+1) (k+1) = C ((k : ℤ)+2) * P s (k+1) + (X + C ((s : ℤ)-k)) * P s k := by
  rw [P]

theorem delta_P (s k : ℕ) :
    delta (P s (k+1)) =
      C ((k : ℤ)+2) * P s (k+1) + C ((s : ℤ)-k) * P s k := by
  induction s generalizing k with
  | zero =>
    cases k <;> simp [P, delta]
  | succ s ih =>
    cases k with
    | zero =>
      rw [P_step s 0, delta_affine, ih, P_first, P_first]
      have hx : delta X = X := by simp [delta]
      rw [hx]
      simp only [Nat.cast_zero, Nat.cast_succ, map_sub, map_add, map_one, map_zero, map_ofNat]
      ring
    | succ k =>
      rw [P_step s (k+1), delta_affine, ih, ih, P_step s k]
      simp only [Nat.cast_succ, map_sub, map_add, map_one]
      ring

theorem delta_reflect {s i : ℕ} (hi : i ≤ s) :
    delta (P s (s-i)) =
      C ((s : ℤ)+1-i) * P s (s-i) +
        if i < s then C ((i : ℤ)+1) * P s (s-(i+1)) else 0 := by
  rcases lt_or_eq_of_le hi with h|h
  · have hs : s-i = (s-(i+1))+1 := by omega
    rw [ite_eq_left h, hs, delta_P, Nat.cast_sub (by omega : i+1 ≤ s), Nat.cast_succ,
        show (s:ℤ)-(i+1)+2 = s+1-i by ring, show (s:ℤ)-(s-(i+1)) = i+1 by ring]
  · subst i
    simp [delta]

theorem delta_combination (s : ℕ) (a : ℕ → ℤ) :
    delta (∑ i ∈ range (s+1), C (a i) * P s (s-i)) =
      (∑ i ∈ range (s+1), C (a i * ((s : ℤ)+1-i)) * P s (s-i)) +
      ∑ i ∈ range s, C (a i * ((i : ℤ)+1)) * P s (s-(i+1)) := by
  have h (p : ℤ[X]) : delta p = act 1 0 p := by simp [act]
  rw [h, act_sum]
  have hs : (∑ i ∈ range s, C (a i * ((i : ℤ)+1)) * P s (s-(i+1))) =
      ∑ i ∈ range (s+1), if i < s then C (a i * ((i : ℤ)+1)) * P s (s-(i+1)) else 0 := by
    rw [sum_range_succ, ite_eq_right (Nat.lt_irrefl _), add_zero]
    exact sum_congr rfl fun i hi => (ite_eq_left (mem_range.mp hi)).symm
  rw [hs, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  rw [act_mul, ← h, delta_reflect (mem_range_succ_iff.mp hi), mul_add]
  split <;> simp [map_mul, mul_assoc]

/-- Pass a run of g zero bits through an initial run of s ones. -/
theorem block_expansion (s g : ℕ) :
    act g 0 (X^(s+1)) =
      ∑ i ∈ range (s+1), C (diff (s+1) i g) * P s (s-i) := by
  induction g with
  | zero =>
    rw [sum_range_succ']
    simp [act]
  | succ g ih =>
    have ha := act_even g 0 (X^(s+1))
    rw [mul_zero] at ha
    rw [ha, ih, delta_combination s (fun i => diff (s+1) i g)]
    rw [sum_range_succ', sum_range_succ' (fun i => C (diff (s+1) i (g+1)) * P s (s-i)),
      add_right_comm, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl ?_
      intro i _
      rw [diff_power, map_add, add_mul, Nat.cast_succ, ← sub_sub,
        mul_comm (diff _ (i+1) g), mul_comm (diff _ i g)]

end Blocks
end SequenceProofs
