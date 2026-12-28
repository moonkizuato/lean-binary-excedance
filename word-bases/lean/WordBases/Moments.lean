module
public import WordBases.Affine

/-! Rigidity of integral sums of powers near the origin. -/
@[expose] public section
namespace WordBases
namespace Moments
open Finset

/-- Consecutive positive bases, with arbitrary integral coefficients. -/
def value (a : ℕ → ℤ) (n t : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), a i * ((i:ℤ)+1)^t

private def diff (a : ℕ → ℤ) (n k t : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), a i * ((i:ℤ)+1)^t * ∏ j ∈ range k, ((i:ℤ)-j)

private theorem step (a : ℕ → ℤ) (n k t : ℕ) :
    diff a n (k+1) t = diff a n k (t+1) - ((k:ℤ)+1)*diff a n k t := by
  unfold diff
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_range_succ,pow_succ]
  ring

private theorem estimate (a : ℕ → ℤ) (n k t : ℕ)
    (h : ∀ i ≤ k, |value a n (t+i)| ≤ 1) :
    |diff a n k t| ≤ ((k+1).factorial : ℤ) := by
  induction k generalizing t with
  | zero =>
    simpa [diff,value] using h 0 le_rfl
  | succ k ih =>
    have h₁ := ih (t+1) (fun i hi => by
      rw [show t+1+i=t+(i+1) by omega]; exact h (i+1) (by omega))
    have h₀ := ih t (fun i hi => h i (by omega))
    rw [step]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℤ)+1)]
    refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (k:ℤ)+1))).trans ?_
    rw [Nat.factorial_succ (k+1)]
    push_cast
    exact le_of_eq (by ring)

private theorem product (n : ℕ) :
    (∏ j ∈ range n, ((n:ℤ)-j)) = (n.factorial:ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ',Nat.factorial_succ]
    push_cast
    simp only [add_sub_add_right_eq_sub,sub_zero,ih,mul_comm]

private theorem isolate (a : ℕ → ℤ) (n t : ℕ) :
    diff a n n t = a n * ((n:ℤ)+1)^t * n.factorial := by
  unfold diff
  rw [sum_eq_single_of_mem n (mem_range.mpr (by omega)),product]
  intro i hi hn
  rw [prod_eq_zero (i:=i) (mem_range.mpr (show i < n by simp at hi; omega))
    (sub_self (i:ℤ)),mul_zero]

private theorem drop_top {n : ℕ} {a : ℕ → ℤ} (z : a (n+1) = 0) (t : ℕ) :
    value a (n+1) t = value a n t := by
  unfold value
  rw [sum_range_succ _ (n+1),z,zero_mul,add_zero]

/-- A window of n+1 unit-bounded values starting at any t ≥ 2
forces all nonconstant coefficients to vanish. -/
theorem window {a : ℕ → ℤ} {n t : ℕ} (ht : 2 ≤ t)
    (h : ∀ i ≤ n, |value a n (t+i)| ≤ 1) :
    ∀ i, 0 < i → i ≤ n → a i = 0 := by
  induction n with
  | zero => intro i hi hj; omega
  | succ n ih =>
    have bound := estimate a (n+1) (n+1) t h
    rw [isolate,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (((n+1:ℕ):ℤ)+1)^t),
      abs_of_nonneg (by positivity : 0 ≤ ((n+1).factorial:ℤ)),
      Nat.factorial_succ (n+1),Nat.cast_mul] at bound
    have top : a (n+1) = 0 := by
      by_contra ne
      have small := le_of_mul_le_mul_right bound (show (0:ℤ) < (n+1).factorial by positivity)
      have lo := mul_le_mul (Int.one_le_abs ne)
        (pow_le_pow_right₀ (show (1:ℤ) ≤ ((n+1:ℕ):ℤ)+1 by omega) ht) (by positivity) (by positivity)
      have bad := lo.trans small
      push_cast at bad
      nlinarith
    intro i hi hj
    rcases lt_or_eq_of_le hj with lt|rfl
    · apply ih _ i hi (by omega)
      intro k hk
      rw [← drop_top top]
      exact h k (by omega)
    · exact top

private theorem ratio (b : ℕ) (t : ℕ) :
    (t:ℤ)*(b:ℤ)^t ≤ (b:ℤ)*((b:ℤ)+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have part := add_le_add ih (pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ b)
      (show (b:ℤ) ≤ (b:ℤ)+1 by omega) t)
    have last := mul_le_mul_of_nonneg_right part (by positivity : (0:ℤ) ≤ b)
    convert last using 1 <;> ring

private theorem lower_terms (a : ℕ → ℤ) (n t : ℕ) :
    |value a n t| ≤ (∑ i ∈ range (n+1), |a i|) * ((n:ℤ)+1)^t := by
  unfold value
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ ((i:ℤ)+1)^t)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by simp only [mem_range] at hi; omega) t) (abs_nonneg _)

/-- Arbitrarily many, possibly nonconsecutive, small values also suffice. -/
theorem unbounded {a : ℕ → ℤ} {n : ℕ}
    (h : {t | |value a n t| ≤ 1}.Infinite) :
    ∀ i, 0 < i → i ≤ n → a i = 0 := by
  induction n with
  | zero => intro i hi hj; omega
  | succ n ih =>
    have top : a (n+1) = 0 := by
      by_contra ne
      let K := ∑ i ∈ range (n+1), |a i|
      let b : ℤ := n+1
      obtain ⟨t,ht,big⟩ := h.exists_gt (b*(K+1)).natAbs
      have lt : b*(K+1) < (t:ℤ) := by
        exact lt_of_le_of_lt (Int.le_natAbs) (by exact_mod_cast big)
      have eq : a (n+1) * (b+1)^t = value a (n+1) t - value a n t := by
        unfold value b
        rw [sum_range_succ _ (n+1)]
        push_cast
        ring
      have tople : (b+1)^t ≤ |a (n+1) * (b+1)^t| := by
        rw [abs_mul,abs_of_nonneg (by unfold b; positivity : 0 ≤ (b+1)^t)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (Int.one_le_abs ne) (show 0 ≤ (b+1)^t by unfold b; positivity)
      have base : (1:ℤ) ≤ b^t := one_le_pow₀ (by unfold b; omega)
      rw [eq] at tople
      have trap : (b+1)^t ≤ (K+1)*b^t := by
        calc
          _ ≤ |value a (n+1) t| + |value a n t| := tople.trans (abs_sub _ _)
          _ ≤ 1 + K*b^t := add_le_add ht (lower_terms a n t)
          _ ≤ (K+1)*b^t := by rw [add_mul,one_mul,add_comm]; exact add_le_add le_rfl base
      have rat : (t:ℤ)*b^t ≤ b*(b+1)^t := by
        simpa only [Nat.cast_add,Nat.cast_one,b] using ratio (n+1) t
      have last := rat.trans (mul_le_mul_of_nonneg_left trap (by unfold b; positivity))
      rw [← mul_assoc] at last
      exact (not_le_of_gt lt) (le_of_mul_le_mul_right last (by omega))
    intro i hi hj
    rcases lt_or_eq_of_le hj with lt|rfl
    · apply ih _ i hi (by omega)
      simpa only [drop_top top] using h
    · exact top

end Moments
end WordBases
