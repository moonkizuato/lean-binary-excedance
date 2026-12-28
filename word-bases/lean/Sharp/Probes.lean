module

public import Sharp.Decoder

/-! Recovering the word from finitely many scalar observations.
The proof crosses denominators and works over any linearly ordered commutative ring. -/
@[expose] public section

namespace Sharp
namespace Weighted
open SequenceProofs

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
         {a : ℕ → R}

private theorem parity_cases (x : ℕ) : ∃ u, x = 2*u ∨ x = 2*u+1 := by
  have := Nat.div_add_mod x 2
  exact ⟨x/2, by omega⟩

theorem recover (a0 : a 0 = 1) (ha : ∀ i, 0 < a i) {c d : R} (hc : 0 < c) (hd : 0 < d)
    (x y : ℕ) (h : ∀ i, c*T a x i = d*T a y i) : x = y := by
  by_cases hz : x+y = 0
  · omega
  obtain ⟨u,hx|hx⟩ := parity_cases x <;> obtain ⟨v,hy|hy⟩ := parity_cases y
  · rw [hx,hy,T_zero a0,T_zero a0] at h
    have he := recover a0 ha hc hd u v (peel_down a0 ha h)
    omega
  · rw [hx,hy] at h
    exact False.elim (distinguish a0 ha hc u v h)
  · rw [hx,hy] at h
    exact False.elim (distinguish a0 ha hd v u (fun i => (h i).symm))
  · rw [hx,hy,T_one,T_one] at h
    have he := recover a0 ha hc hd u v (peel_up ha h)
    omega
termination_by x+y
decreasing_by all_goals omega

theorem projective (a0 : a 0 = 1) (ha : ∀ i, 0 < a i) (x y : ℕ) :
    (∀ i, T a y 0 * T a x i = T a x 0 * T a y i) ↔ x = y :=
  ⟨fun h => recover a0 ha (T_pos a0 ha _) (T_pos a0 ha _) x y h, by rintro rfl i; rfl⟩

theorem triangle (a0 : a 0 = 1) (ha : ∀ i, 0 < a i) {x y r : ℕ} {c d : R}
    (h : ∀ j, j ≤ r → c*T a (2^j*x) 0 = d*T a (2^j*y) 0) (i j : ℕ) (hj : j+i ≤ r) :
    c*T a (2^j*x) i = d*T a (2^j*y) i := by
  induction i generalizing j with
  | zero => exact h j hj
  | succ i ih =>
    have e := ih (j+1) (by omega)
    rw [pow_succ', mul_assoc, mul_assoc 2 _ y, T_zero a0, T_zero a0,
      down, down, mul_left_comm c, mul_left_comm d] at e
    have ee := mul_left_cancel₀ (ha _).ne' e
    rw [mul_add, mul_add, ih j (by omega), mul_left_comm c, mul_left_comm d] at ee
    exact mul_left_cancel₀ (ha _).ne' (add_left_cancel ee)

/-- The r+1 probes at x, 2x, ..., 2^r x determine any word of weight at most r. -/
theorem probes (a0 : a 0 = 1) (ha : ∀ i, 0 < a i) {x y r : ℕ}
    (hx : wt x ≤ r) (hy : wt y ≤ r) :
    (∀ j, j ≤ r → T a y 0 * T a (2^j*x) 0 = T a x 0 * T a (2^j*y) 0) ↔ x = y := by
  constructor
  · intro h
    apply (projective a0 ha x y).mp
    intro i
    rcases le_or_gt i r with hi|hi
    · simpa using triangle a0 ha h i 0 (by omega)
    · rw [T_off a0 x _ (hx.trans_lt hi), T_off a0 y _ (hy.trans_lt hi), mul_zero,mul_zero]
  · rintro rfl _ _; rfl

def qWeight (q : R) : ℕ → R
  | 0 => 1
  | i+1 => 1 + q * qWeight q i

theorem qPositive {q : R} (hq : 0 ≤ q) (i : ℕ) : 0 < qWeight q i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih => exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq ih.le)

theorem q_probes {q : R} (hq : 0 ≤ q) {x y r : ℕ} (hx : wt x ≤ r) (hy : wt y ≤ r) :
    let v := T (qWeight q)
    (∀ j, j ≤ r → v y 0 * v (2^j*x) 0 = v x 0 * v (2^j*y) 0) ↔ x = y :=
  probes rfl (qPositive hq) hx hy

theorem qOne (i : ℕ) : qWeight (1:R) i = (i:R)+1 := by
  induction i with
  | zero => simp [qWeight]
  | succ i ih => rw [qWeight, ih, Nat.cast_add, Nat.cast_one]; ring

theorem T_special (x i : ℕ) : T (qWeight (1:ℤ)) x i = (row x i : ℤ) := by
  induction x using Nat.binaryRec generalizing i with
  | zero => simp
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false, T_zero (a:=qWeight (1:ℤ)) rfl, down, row_even, ih, ih,
        qOne, qOne]
      push_cast
      ring
    | true =>
      rw [Nat.bit_true, T_one]
      cases i with
      | zero => rw [up, qOne, ih, row_odd_zero]; simp
      | succ i =>
        rw [up, ih, ih, qOne, row_odd_succ]
        push_cast
        ring

theorem count_probes {x y r : ℕ} (hx : wt x ≤ r) (hy : wt y ≤ r) :
    (∀ j, j ≤ r → a329369 y * a329369 (2^j*x) = a329369 x * a329369 (2^j*y)) ↔ x = y := by
  have h := q_probes (show (0:ℤ) ≤ 1 by decide) hx hy
  simp only [T_special, row_first] at h
  exact_mod_cast h

end Weighted
end Sharp
