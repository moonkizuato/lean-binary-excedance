module

public import SequenceProofs.SeedSplit
public import SequenceProofs.A379817

/-!
# Why the prefix product appears in A329369 (10)

The rational product is a quotient of two A284005 values. After the
factorials on the two edges are cancelled, it is exactly the ratio
needed in the first-departure identity for flow.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Tags

open RowPoly

/-- Explicit width makes the product meaningful even when the suffix
has leading zeros. All divisions used below have nonzero denominators. -/
def mult (w n k : ℕ) : ℚ :=
  ∏ i ∈ range k, (1 + 1 / (wt (pref w n (i+1)) : ℚ))

theorem mult_pos (w n k : ℕ) : 0 < mult w n k := by
  induction k with
  | zero => simp [mult]
  | succ k ih =>
    rw [mult, prod_range_succ]
    exact mul_pos ih (add_pos_of_pos_of_nonneg one_pos (div_nonneg one_pos.le (Nat.cast_nonneg _)))

theorem weight_factor (u : ℕ) :
    (1 + 1 / ((u:ℚ)+1)) * (1+u) = 1+(u+1 : ℚ) := by
  have h : (u:ℚ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero u
  rw [add_mul, add_comm 1 (u:ℚ), div_mul_cancel₀ _ h]
  ring

theorem mult_count {w x k : ℕ} (hx : x < 2^w) (hk : k ≤ w) :
    mult (w+1) (2^w+x) (k+1) * a284005 (pref w x k) =
      a284005 (2^k+pref w x k) := by
  induction k with
  | zero =>
    have hu : wt 1 = 1 := by simpa using wt_odd 0
    simp [mult, pref_top (Nat.zero_le _), pref_zero hx, hu]
    ring
  | succ k ih =>
    have hl : k < w := hk
    have hu : (2^(k+1)+pref w x (k+1))/2 = 2^k+pref w x k := by
      rw [pow_succ', Nat.mul_add_div (by decide : 0 < 2), pref_half hl]
    have ht : wt (2^(k+1)+pref w x (k+1)) = wt (pref w x (k+1))+1 :=
      wt_top (pref_lt hx hk)
    rw [mult, prod_range_succ, ← mult, pref_top hk, a284005_step (pref w x (k+1)),
      a284005_step (2^(k+1)+pref w x (k+1)), pref_half hl, hu, ht]
    push_cast
    rw [← ih hl.le, mul_assoc, ← mul_assoc (1+1/(_+1) : ℚ), weight_factor]
    ring

theorem mult_edge {w x k : ℕ} (hx : x < 2^w) (hk : k ≤ w) :
    let v := pref w x k
    let u := 2^k+v
    mult (w+1) (2^w+x) (k+1) * a341392 v =
      ((wt u : ℚ)+1) * a341392 u := by
  let v := pref w x k
  let u := 2^k+v
  have h : wt u = wt v+1 := wt_top (pref_lt hx hk)
  have he (a : ℕ) : a284005 a = a341392 a * (wt a+1).factorial := by
    rw [← row_last_eq, row_last]
  have ha : mult (w+1) (2^w+x) (k+1) * a284005 v = a284005 u := mult_count hx hk
  rw [he v, he u, Nat.factorial_succ (wt u), h] at ha
  push_cast at ha
  change mult (w+1) (2^w+x) (k+1) * a341392 v = ((wt u : ℚ)+1) * a341392 u
  rw [h]
  push_cast
  apply mul_right_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (wt v+1) :
    ((wt v+1).factorial:ℚ) ≠ 0)
  rw [mul_assoc, ha]
  ring

/-- The printed product, indexed from the highest bit. -/
def prefixFactor (n k : ℕ) : ℚ :=
  ∏ i ∈ range k, (1 + 1 / (wt (n / 2^(Nat.log 2 n-i)) : ℚ))

theorem prefixFactor_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    prefixFactor n k = mult n.size n k := by
  simp [prefixFactor, mult, pref, size_of_pos hn]

theorem pref_pos {n : ℕ} (hn : 0 < n) (i : ℕ) :
    0 < wt (n / 2^(Nat.log 2 n-i)) := by
  have hp := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le (Nat.log 2 n) i)).trans
    (Nat.pow_log_le_self 2 hn.ne')
  have hx := Nat.div_pos hp (Nat.two_pow_pos _)
  rw [RowPoly.wt_low hx]
  exact Nat.succ_pos _

/-- Suffix totals with the first k digits constrained to remain on the edge. -/
def mass (n k : ℕ) : ℕ := flow n.size n k 0

/-- Difference of consecutive suffix totals. -/
def c (n k : ℕ) : ℚ := (mass n k : ℚ) - mass n (k+1)

theorem wt_pos {n : ℕ} (hn : 0 < n) : 0 < wt n := by
  rw [wt_low hn]
  exact Nat.succ_pos _

theorem mass_bound {n k : ℕ} (hn : 0 < n) (hk : n.size ≤ k) : mass n k = 0 := by
  rcases lt_or_eq_of_le hk with h|h
  · exact flow_above h n 0
  · rw [← h, mass, flow_full, seed, ite_eq_right (wt_pos hn).ne]

theorem flow_ratio {w x k : ℕ} (hx : x < 2^w) (hk : k ≤ w) :
    (flow (w+1) (2^w+x) k 0 : ℚ) - flow (w+1) (2^w+x) (k+1) 0 =
      mult (w+1) (2^w+x) k * flow w x k 0 := by
  cases k with
  | zero =>
    rw [flow_first hx 0, Nat.cast_add, add_sub_cancel_left]
    simp [mult]
  | succ k =>
    have h := flow_split hx hk 0
    have he := mult_edge hx (Nat.le_of_succ_le hk)
    dsimp only at h he
    have hp : (a341392 (pref w x k) : ℚ) ≠ 0 := by exact_mod_cast (edge_pos _).ne'
    apply mul_left_cancel₀ hp
    rw [mul_sub, ← Nat.cast_mul, ← Nat.cast_mul, h, Nat.cast_add, add_sub_cancel_left]
    push_cast
    rw [← he]
    ring

end Tags
end SequenceProofs
