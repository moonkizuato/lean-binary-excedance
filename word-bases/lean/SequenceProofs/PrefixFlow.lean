module

public import SequenceProofs.FactorialBasis
public import SequenceProofs.Reversed

/-!
# Prefix contributions to the reversed auxiliary table

For a prefix p put its edge value in column wt(p), with all other
columns zero. Reading the remaining bits evolves that column vector.
For each prefix length, flow records the contribution still coming from
the edge at that stage.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Tags

open RowPoly

/-- Prefix of length k in the word n padded to width w, with k capped at w. -/
def pref (w n k : ℕ) : ℕ := n / 2^(w-k)

theorem pref_zero {w n : ℕ} (hn : n < 2^w) : pref w n 0 = 0 := by
  rw [pref, Nat.sub_zero, Nat.div_eq_of_lt hn]

@[simp] theorem pref_full (w n : ℕ) : pref w n w = n := by simp [pref]

theorem pref_strip (w n k : ℕ) : pref (w+1) n (k+1) = pref w n k := by
  simp only [pref, Nat.add_sub_add_right]

theorem pref_cut {w k : ℕ} (hk : k ≤ w) (n : ℕ) :
    pref (w+1) n k = pref w (n/2) k := by
  rw [pref, pref, Nat.div_div_eq_div_mul, show w+1-k = w-k+1 by omega, pow_succ']

theorem pref_half {w k : ℕ} (hk : k < w) (n : ℕ) :
    pref w n (k+1) / 2 = pref w n k := by
  rw [pref, pref, Nat.div_div_eq_div_mul, ← pow_succ, show w-(k+1)+1 = w-k by omega]

theorem pref_extend {w k : ℕ} (hk : k < w) (n : ℕ) :
    pref w n (k+1) = 2*pref w n k + pref w n (k+1)%2 := by
  rw [← pref_half hk n, Nat.div_add_mod]

theorem pref_lt {w n k : ℕ} (hn : n < 2^w) (hk : k ≤ w) : pref w n k < 2^k := by
  rw [pref, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_of_le hk]
  exact hn

theorem pref_top {w k : ℕ} (hk : k ≤ w) (x : ℕ) :
    pref (w+1) (2^w+x) (k+1) = 2^k + pref w x k := by
  rw [pref_strip, pref, pref]
  conv_lhs => rw [← Nat.pow_sub_mul_pow 2 hk, Nat.mul_add_div (Nat.two_pow_pos _)]

theorem edge_zero : a341392 0 = 1 := by simp [← row_last_eq]

theorem edge_even (n : ℕ) : a341392 (2*n) = (wt n+1)*a341392 n := by
  rw [← row_last_eq, ← row_last_eq, wt_even, row_even, row_vanish (Nat.lt_succ_self _)]
  simp

theorem edge_odd (n : ℕ) : a341392 (2*n+1) = a341392 n := by
  rw [← row_last_eq, ← row_last_eq, wt_odd, row_odd_succ, row_vanish (Nat.lt_succ_self _)]
  simp

theorem edge_pos (n : ℕ) : 0 < a341392 n := by
  induction n using Nat.binaryRec with
  | zero => rw [edge_zero]; decide
  | bit b n ih =>
    cases b with
    | false => rw [Nat.bit_false, edge_even]; exact Nat.mul_pos (Nat.succ_pos _) ih
    | true => rw [Nat.bit_true, edge_odd]; exact ih

def seed (p r : ℕ) : ℕ := if r = wt p then a341392 p else 0

def step (b : ℕ) (v : ℕ → ℕ) : ℕ → ℕ :=
  if b = 1 then addOne v else addZero v

theorem step_row (n : ℕ) : step (n%2) (row (n/2)) = row n := by
  have hn := Nat.div_add_mod n 2
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · rw [h, add_zero] at hn
    rw [step, h, ite_eq_right (by decide : ¬0 = 1)]
    funext i
    conv_rhs => rw [← hn, row_even]
    rfl
  · rw [h] at hn
    rw [step, h, ite_eq_left rfl]
    conv_rhs => rw [← hn, row_odd_eq]

def travel : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, _, v => v
  | w+1, n, v => step (n%2) (travel w (n/2) v)

theorem travel_row {w n : ℕ} (hn : n < 2^w) :
    travel w n (seed 0) = row n := by
  induction w generalizing n with
  | zero =>
    have h : n = 0 := by simpa using hn
    funext i
    simp [h, travel, seed, edge_zero]
  | succ w ih =>
    rw [pow_succ] at hn
    rw [travel, ih (by omega : n/2 < 2^w), step_row]

theorem travel_first (w n : ℕ) (v : ℕ → ℕ) :
    travel (w+1) n v = travel w n (step (n/2^w%2) v) := by
  induction w generalizing n with
  | zero => simp [travel]
  | succ w ih =>
    rw [travel, ih, Nat.div_div_eq_div_mul, ← pow_succ']
    rfl

theorem travel_lower {w l : ℕ} (hl : l ≤ w) (x : ℕ) (v : ℕ → ℕ) :
    travel l (2^w+x) v = travel l x v := by
  induction l generalizing w x with
  | zero => rfl
  | succ l ih =>
    cases w with
    | zero => omega
    | succ w =>
      rw [travel, travel, pow_succ', Nat.mul_add_mod, Nat.mul_add_div (by decide : 0 < 2),
        ih (by omega : l ≤ w)]

def flow (w n k : ℕ) : ℕ → ℕ :=
  if k ≤ w then travel (w-k) n (seed (pref w n k)) else fun _ => 0

theorem flow_above {w k : ℕ} (hk : w < k) (n r : ℕ) : flow w n k r = 0 := by
  rw [flow, ite_eq_right hk.not_ge]

theorem flow_zero {w n : ℕ} (hn : n < 2^w) : flow w n 0 = row n := by
  rw [flow, ite_eq_left (Nat.zero_le w), Nat.sub_zero, pref_zero hn, travel_row hn]

@[simp] theorem flow_full (w n : ℕ) : flow w n w = seed n := by
  simp [flow, travel]

theorem flow_last {w k : ℕ} (hk : k ≤ w) (n : ℕ) :
    flow (w+1) n k = step (n%2) (flow w (n/2) k) := by
  rw [flow, flow, ite_eq_left hk, ite_eq_left (by omega : k ≤ w+1),
    pref_cut hk, show w+1-k = w-k+1 by omega, travel]

theorem flow_pad {w n : ℕ} (hn : n < 2^w) (k : ℕ) :
    flow w n k = flow n.size n (k-(w-n.size)) := by
  have hw := Nat.size_le.mpr hn
  by_cases hk : k ≤ w-n.size
  · have hp : pref w n k = 0 := Nat.div_eq_of_lt (Nat.size_le.mp (by omega : n.size ≤ w-k))
    rw [Nat.sub_eq_zero_of_le hk, flow_zero (Nat.lt_size_self n), flow,
      ite_eq_left (by omega : k ≤ w), hp, travel_row (Nat.size_le.mp (by omega : n.size ≤ w-k))]
  · rw [flow, flow, show w-k = n.size-(k-(w-n.size)) by omega, pref, pref,
      show w-k = n.size-(k-(w-n.size)) by omega]
    simp only [show (k ≤ w) = (k-(w-n.size) ≤ n.size) by exact propext (by omega)]

end Tags
end SequenceProofs
