module

public import SequenceProofs.TagCoefficients

/-!
# Tagging the right edge with powers of X

Take differences of successive prefix flows in each column. At the
edge, only the full-length prefix survives. In all other columns the
old linear update carries over unchanged to the polynomials.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Tags

open Polynomial

def F (n k : ℕ) : ℕ → ℕ := flow n.size n k

theorem size_even {n : ℕ} (hn : n ≠ 0) : (2*n).size = n.size+1 :=
  Nat.size_bit (b := false) (n := n) (by simp [hn])

theorem size_odd (n : ℕ) : (2*n+1).size = n.size+1 :=
  Nat.size_bit (b := true) (n := n) (by simp)

theorem F_even {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n.size) :
    F (2*n) k = addZero (F n k) := by
  rw [F, size_even hn, flow_last hk]
  simp [step, F]

theorem F_odd {n k : ℕ} (hk : k ≤ n.size) :
    F (2*n+1) k = addOne (F n k) := by
  rw [F, size_odd, flow_last hk]
  simp [step, F, show (2*n+1)/2 = n by omega]

theorem bit_size {n : ℕ} {b : Bool} (hb : n = 0 → b = true) :
    (Nat.bit b n).size = n.size+1 := by
  cases b with
  | false => exact size_even (by intro he; cases hb he)
  | true => exact size_odd n

theorem F_range (n k : ℕ) : ∀ r, wt n < r → F n k r = 0 := by
  induction n using Nat.binaryRec' with
  | zero =>
    intro r hr
    cases k with
    | zero => rw [wt_zero] at hr; simp [F, seed, hr.ne']
    | succ k => exact flow_above (by simp : (0:ℕ).size < k+1) 0 r
  | bit b n hb ih =>
    let u := Nat.bit b n
    have hsz : u.size = n.size + 1 := bit_size hb
    intro r hr
    by_cases hk : k ≤ n.size
    · cases b with
      | false =>
        have hn : n ≠ 0 := by intro h; cases hb h
        rw [Nat.bit_false, wt_even] at hr
        rw [Nat.bit_false, F_even hn hk, addZero, addOne, ih r hr, ih (r+1) (by omega)]
        simp
      | true =>
        rw [Nat.bit_true, wt_odd] at hr
        rw [Nat.bit_true, F_odd hk]
        cases r with
        | zero => omega
        | succ r => rw [addOne, ih r (by omega), ih (r+1) (by omega)]; simp
    · change F u k r = 0
      rcases lt_or_eq_of_le (show u.size ≤ k by omega) with h|h
      · exact flow_above h _ _
      rw [← h, F, flow_full, seed, ite_eq_right hr.ne']

theorem F_edge {n k : ℕ} (hk : k ≤ n.size) : F n k (wt n) = a341392 n := by
  induction n using Nat.binaryRec' with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    simp [hk0, F, seed]
  | bit b n hb ih =>
    by_cases h : k ≤ n.size
    · cases b with
      | false =>
        have hn : n ≠ 0 := by intro e; cases hb e
        rw [Nat.bit_false, F_even hn h, wt_even, edge_even, addZero, addOne,
          ih h, F_range _ _ _ (Nat.lt_succ_self _)]
        simp
      | true =>
        rw [Nat.bit_true, F_odd h, wt_odd, edge_odd, addOne, ih h,
          F_range _ _ _ (Nat.lt_succ_self _)]
        simp
    · have hsz := bit_size hb
      have he : k = (Nat.bit b n).size := by omega
      rw [he, F, flow_full, seed, ite_eq_left rfl]

theorem F_late {n r k : ℕ} (hr : r ≠ wt n) (hk : n.size ≤ k) :
    F n k r = 0 := by
  rcases lt_or_eq_of_le hk with h|h
  · exact flow_above h _ _
  rw [← h, F, flow_full, seed, ite_eq_right hr]

def term (n r k : ℕ) : ℚ := (F n k r : ℚ) - F n (k+1) r

theorem term_late {n r k : ℕ} (hr : r ≠ wt n) (hk : n.size ≤ k) :
    term n r k = 0 := by
  rw [term, F_late hr hk, F_late hr (by omega : n.size ≤ k+1), sub_self]

theorem step_even {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ wt n) (k : ℕ) :
    F (2*n) k r = (r+1) * (F n k r + (r+2) * F n k (r+1)) := by
  by_cases hk : k ≤ n.size
  · rw [F_even hn hk, addZero, addOne]
  rw [F_late (by rwa [wt_even]) (by rw [size_even hn]; omega)]
  change 0 = (r+1) * (flow n.size n k r + (r+2) * flow n.size n k (r+1))
  rw [flow_above (lt_of_not_ge hk), flow_above (lt_of_not_ge hk)]
  simp

theorem step_odd {n r : ℕ} (hr : r ≠ wt n+1) (k : ℕ) :
    F (2*n+1) k r = addOne (F n k) r := by
  by_cases hk : k ≤ n.size
  · rw [F_odd hk]
  rw [F_late (by rwa [wt_odd]) (by rw [size_odd]; omega)]
  cases r <;> simp [addOne, F, flow_above (lt_of_not_ge hk)]

noncomputable def tagged (n r : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n.size+1), C (term n r k) * X^(pref n.size n k)

theorem tagged_edge (n : ℕ) : tagged n (wt n) = C (a341392 n : ℚ) * X^n := by
  rw [tagged, sum_range_succ]
  have he : (∑ k ∈ range n.size, C (term n (wt n) k) * X^(pref n.size n k)) = 0 := by
    refine sum_eq_zero ?_
    intro k hk
    have hl := mem_range.mp hk
    rw [term, F_edge hl.le, F_edge hl, sub_self, map_zero, zero_mul]
  have hx : F n (n.size+1) (wt n) = 0 := flow_above (Nat.lt_succ_self _) _ _
  rw [he, zero_add, term, hx, F_edge (le_refl _), Nat.cast_zero, sub_zero, pref_full]

theorem tagged_step {n p r : ℕ} (hr : r ≠ wt p) (hs : p.size = n.size+1) (hp : p/2 = n) :
    tagged p r = ∑ k ∈ range (n.size+1), C (term p r k) * X^(pref n.size n k) := by
  rw [tagged, sum_range_succ, term_late hr (le_refl _), map_zero, zero_mul, add_zero, hs]
  refine sum_congr rfl ?_
  intro k hk
  rw [pref_cut (mem_range_succ_iff.mp hk), hp]

theorem tagged_even {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ wt n) :
    tagged (2*n) r = C ((r:ℚ)+1) * (tagged n r + C ((r:ℚ)+2) * tagged n (r+1)) := by
  rw [tagged_step (by rwa [wt_even]) (size_even hn) (by simp), tagged, tagged, mul_sum,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro k _
  simp only [term, step_even hn hr]
  push_cast
  simp only [map_sub, map_add, map_mul]
  ring

theorem tagged_odd_first (n : ℕ) : tagged (2*n+1) 0 = tagged n 0 := by
  rw [tagged_step (by simp) (size_odd n) (by omega), tagged]
  simp only [term, step_odd (by omega : 0 ≠ wt n + 1), addOne]

theorem tagged_odd {n r : ℕ} (hr : r ≠ wt n) :
    tagged (2*n+1) (r+1) = tagged n r + C ((r:ℚ)+2) * tagged n (r+1) := by
  rw [tagged_step (by simp [hr]) (size_odd n) (by omega), tagged, tagged, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k _
  simp only [term, step_odd (by omega : r+1 ≠ wt n + 1), addOne]
  push_cast
  simp only [map_sub, map_add, map_mul]
  ring

end Tags
end SequenceProofs
