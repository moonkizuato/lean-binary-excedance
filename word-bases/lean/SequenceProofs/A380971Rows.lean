module

public import SequenceProofs.Triangle

/-!
# The two binary recurrences in A380971

Use the coefficient of X^j as column j (the zero column is zero).
For A380944 we retain the source's forward column numbering and use
signed factors even outside the finite row. B(n,0) = 1 and the odd
rule applies to the zero parent as well.
-/

@[expose] public section

open Finset

namespace SequenceProofs
namespace Kurkov

def Bstep (bit : Bool) (n : ℕ) (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | i+1 => if bit then v (i+1) + v i else ((wt n : ℤ)-i) * (v (i+1)+v i)

def B : ℕ → ℕ → ℤ :=
  Nat.binaryRec (motive := fun _ => ℕ → ℤ)
    (fun j => if j = 0 then 1 else 0) Bstep

def a380944 (n : ℕ) : ℤ := B n (wt n)

@[simp] theorem B_zero (i : ℕ) : B 0 i = if i = 0 then 1 else 0 := by
  rw [B, Nat.binaryRec_zero]

theorem B_odd_row (n : ℕ) : B (2*n+1) = Bstep true n (B n) := by
  rw [show 2*n+1 = Nat.bit true n from rfl, B, Nat.binaryRec_eq true n (.inr (fun _ => rfl))]

theorem B_even_row (n : ℕ) : B (2*n) = Bstep false n (B n) := by
  have h : Bstep false 0 (fun i => if i = 0 then 1 else 0) = fun i => if i = 0 then 1 else 0 := by
    funext i
    rcases i with _ | _ | i <;> simp [Bstep]
  rw [show 2*n = Nat.bit false n from rfl, B, Nat.binaryRec_eq false n (.inl h)]

@[simp] theorem B_first (n : ℕ) : B n 0 = 1 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n _ =>
    cases b with
    | false => rw [Nat.bit_false, B_even_row]; rfl
    | true => rw [Nat.bit_true, B_odd_row]; rfl

theorem B_odd (n i : ℕ) : B (2*n+1) (i+1) = B n (i+1) + B n i := by
  rw [B_odd_row]; rfl

theorem B_even (n i : ℕ) : B (2*n) (i+1) = ((wt n : ℤ)-i) * B (2*n+1) (i+1) := by
  rw [B_even_row, B_odd_row]; rfl

theorem B_above {n j : ℕ} (h : wt n < j) : B n j = 0 := by
  induction n using Nat.binaryRec generalizing j with
  | zero => simp [Nat.ne_of_gt (show 0 < j by simpa using h)]
  | bit bit n ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases bit with
      | true =>
        rw [Nat.bit_true, wt_odd] at h
        rw [Nat.bit_true, B_odd, ih (by omega : wt n < j+1), ih (by omega : wt n < j)]
        ring
      | false =>
        rw [Nat.bit_false, wt_even] at h
        rw [Nat.bit_false, B_even, B_odd]
        by_cases hj : wt n = j
        · rw [hj, sub_self, zero_mul]
        · rw [ih h, ih (by omega : wt n < j), add_zero, mul_zero]

/-- A380944 with the columns in the opposite order, extended by zero. -/
def V (n j : ℕ) : ℤ := if j ≤ wt n then B n (wt n-j) else 0

@[simp] theorem V_first (n : ℕ) : V n 0 = a380944 n := by simp [V, a380944]

theorem V_top (n : ℕ) : V n (wt n) = 1 := by simp [V]

theorem V_above {n j : ℕ} (h : wt n < j) : V n j = 0 := by simp [V, h.not_ge]

theorem V_odd_zero (n : ℕ) : V (2*n+1) 0 = V n 0 := by
  simp only [V_first, a380944, wt_odd, B_odd, B_above (Nat.lt_succ_self _), zero_add]

theorem V_odd (n j : ℕ) : V (2*n+1) (j+1) = V n j + V n (j+1) := by
  rcases lt_trichotomy j (wt n) with hj | hj | hj
  · have he : wt n-j = (wt n-(j+1))+1 := by omega
    simp only [V, wt_odd, Nat.add_sub_add_right, ite_eq_left hj.le,
      ite_eq_left (by omega : j+1 ≤ wt n+1), ite_eq_left (by omega : j+1 ≤ wt n), he, B_odd]
  · subst j
    rw [← wt_odd, V_top, V_top, wt_odd, V_above (Nat.lt_succ_self _), add_zero]
  · rw [V_above (by rw [wt_odd]; omega : wt (2*n+1) < j+1), V_above hj,
      V_above (by omega : wt n < j+1), add_zero]

theorem V_even (n j : ℕ) :
    V (2*n) j = ((j:ℤ)+1)*(V n j + V n (j+1)) - (if j = wt n then (wt n:ℤ) else 0) := by
  rcases lt_trichotomy j (wt n) with h | h | h
  · rw [← V_odd, ite_eq_right h.ne, sub_zero]
    have he : wt n-j = (wt n-(j+1))+1 := by omega
    have ha : (wt n : ℤ) - (↑(wt n-(j+1) : ℕ) : ℤ) = j + 1 := by omega
    simp only [V, wt_even, wt_odd, Nat.add_sub_add_right, ite_eq_left h.le,
      ite_eq_left (by omega : j+1 ≤ wt n+1), he, B_even, ha]
  · subst j
    have he : V (2*n) (wt n) = 1 := by simpa only [wt_even] using V_top (2*n)
    rw [he, V_top, V_above (Nat.lt_succ_self _), ite_eq_left rfl]
    ring
  · rw [V_above (by rw [wt_even]; omega : wt (2*n) < j), V_above h,
      V_above (by omega : wt n < j+1), ite_eq_right h.ne']
    ring

theorem V_ones (r j : ℕ) : V (2^r-1) j = (r.choose j : ℤ) := by
  induction r generalizing j with
  | zero => cases j <;> simp [V, Nat.choose_zero_succ]
  | succ r ih =>
    rw [mersenne_succ]
    cases j with
    | zero => rw [V_odd_zero, ih, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ j => rw [V_odd, ih, ih, Nat.choose_succ_succ, Nat.cast_add]

/-- Coefficients of the original A380971 row polynomial. The binomial
term stops before the top power cancelled by the printed subtraction. -/
def Tstep (bit : Bool) (n : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if bit then v j else
      (j+1)*v (j+1) + if j < wt n then wt n * (wt n).choose j else 0

def T : ℕ → ℕ → ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ → ℕ) (fun _ => 0) Tstep

@[simp] theorem T_zero (i : ℕ) : T 0 i = 0 := by rw [T, Nat.binaryRec_zero]

theorem T_odd_row (n : ℕ) : T (2*n+1) = Tstep true n (T n) := by
  rw [show 2*n+1 = Nat.bit true n from rfl, T, Nat.binaryRec_eq true n (.inr (fun _ => rfl))]

theorem T_even_row (n : ℕ) : T (2*n) = Tstep false n (T n) := by
  have h : Tstep false 0 (fun _ => 0) = fun _ => 0 := by
    funext i; cases i <;> simp [Tstep]
  rw [show 2*n = Nat.bit false n from rfl, T, Nat.binaryRec_eq false n (.inl h)]

@[simp] theorem T_first (n : ℕ) : T n 0 = 0 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n _ =>
    cases b with
    | false => rw [Nat.bit_false, T_even_row]; rfl
    | true => rw [Nat.bit_true, T_odd_row]; rfl

theorem T_odd (n j : ℕ) : T (2*n+1) (j+1) = T n j := by rw [T_odd_row]; rfl

theorem T_even (n j : ℕ) :
    T (2*n) (j+1) = (j+1)*T n (j+1) +
      if j < wt n then wt n * (wt n).choose j else 0 := by
  rw [T_even_row]; rfl

theorem T_above {n j : ℕ} (h : wt n < j) : T n j = 0 := by
  induction n using Nat.binaryRec generalizing j with
  | zero => simp
  | bit b n ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases b with
      | true =>
        rw [Nat.bit_true, wt_odd] at h
        rw [Nat.bit_true, T_odd, ih (by omega : wt n < j)]
      | false =>
        rw [Nat.bit_false, wt_even] at h
        rw [Nat.bit_false, T_even, ih h, ite_eq_right (by omega : ¬ j < wt n)]
        simp

end Kurkov
end SequenceProofs
