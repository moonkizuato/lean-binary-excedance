module
public import WordBases.ShiftSingle

/-! For fixed indices i<j, the ratio of the j-th to the i-th entry
divided by n+2 increases with the row number n. All inequalities are integral. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


theorem mono_choose (a : r≤s) (b : 2*s≤n) : n.choose r ≤ n.choose s := by
  induction s,a using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem step_ratio (l : r<s) (h : s≤n) (g : (n+1).choose s ≤
    (n+1+2)*a*(n+1).choose r) : n.choose s ≤ (n+2)*a*n.choose r := by
  have e : (n+1+2)*(n+1-s) ≤ (n+2)*(n+1-r) := by
    have u : n+1-s+1 ≤ n+1-r := by omega
    have t := Nat.mul_le_mul_left (n+2) u
    rw [mul_add,mul_one] at t
    rw [show n+1+2=n+2+1 by omega,add_mul,one_mul]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<n+1 by omega)
  calc
    _ = (n+1).choose s*(n+1-s) := Nat.choose_mul_succ_eq _ _
    _ ≤ ((n+1+2)*a*(n+1).choose r)*(n+1-s) := Nat.mul_le_mul_right _ g
    _ = ((n+1+2)*(n+1-s))*(a*(n+1).choose r) := by ring
    _ ≤ ((n+2)*(n+1-r))*(a*(n+1).choose r) := Nat.mul_le_mul_right _ e
    _ = (n+2)*a*((n+1).choose r*(n+1-r)) := by ring
    _ = _ := by rw [← Nat.choose_mul_succ_eq];ring

theorem ratio_down (l : r<s) (h : s≤m) (cap : m≤n)
    (g : n.choose s ≤ (n+2)*a*n.choose r) : m.choose s ≤ (m+2)*a*m.choose r := by
  induction n,cap using Nat.le_induction with
  | base => exact g
  | succ n e ih => exact ih (step_ratio l (h.trans e) g)

theorem compare_pow (l : r≤s) (h : s≤n) :
    n^r*s.choose r ≤ s^r*n.choose r := by
  have f : n^r*s.descFactorial r ≤ s^r*n.descFactorial r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have t : n*(s-r) ≤ s*(n-r) := by
        have a : s-r+r=s := by omega
        have b : n-r+r=n := by omega
        nlinarith [Nat.mul_le_mul_right r h]
      rw [pow_succ,pow_succ,Nat.descFactorial_succ,Nat.descFactorial_succ]
      calc
        _ = (n^r*s.descFactorial r)*(n*(s-r)) := by ring
        _ ≤ (s^r*n.descFactorial r)*(s*(n-r)) := Nat.mul_le_mul (ih (by omega)) t
        _ = _ := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    ← mul_assoc,← mul_assoc,mul_right_comm (n^r),mul_right_comm (s^r)] at f
  exact Nat.le_of_mul_le_mul_right f (Nat.factorial_pos _)

theorem adjacent_bound (l : 0<r) (a : r≤s) (b : s≤n)
    (cmp : n.choose r ≤ t*s.choose r) : n≤s*t := by
  have f := Nat.mul_le_mul_left (s^r) cmp
  have d := (compare_pow a b).trans f
  rw [← mul_assoc] at d
  have z := Nat.le_of_mul_le_mul_right d (Nat.choose_pos a)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [pow_succ,pow_succ,mul_assoc] at z
  apply Nat.le_of_mul_le_mul_left _ (show 0<s^w from pow_pos (by omega) _)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b _)).trans z

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
