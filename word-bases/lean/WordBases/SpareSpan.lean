module
public import WordBases.SpareFalling

/-! An upper bound from the missing positions and the preceding falling
factorial bounds force the largest label past a dyadic threshold. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

private theorem polynomial_le (hs : 4≤s) : 4*s*(s-1)≤3*2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [Nat.add_sub_cancel,pow_succ]
    have := show s-1+1=s by omega
    nlinarith

private theorem quadratic_lt (hs : 4≤s) : (2*s*(s-1))^2<9*2^(s+3) := by
  by_cases h : 6≤s
  · induction s, h using Nat.le_induction with
    | base => decide
    | succ s hs ih =>
      have e : (s+1)^2≤2*(s-1)^2 := by
        have := show s-1+1=s by omega
        nlinarith
      rw [Nat.add_sub_cancel,show s+1+3=s+3+1 by omega,pow_succ (2:ℕ) (s+3)]
      nlinarith only [ih (by omega),Nat.mul_le_mul_left (4*s^2) e]
  interval_cases s <;> decide

theorem span_first (hs : 4≤s) (room : 2*s≤M)
    (cap : 2^(s+1)*M.descFactorial s ≤ M^(s+1)) : 2*s*(s-1)<3*M := by
  have upper : 2^(s+3) ≤ M^2 := by
    have hm : 0<M := by omega
    apply Nat.le_of_mul_le_mul_right _ (show 0<(M^s)^2 by positivity)
    calc
      _ ≤ 2^(s+3)*(2^(s-1)*(M.descFactorial s)^2) :=
        Nat.mul_le_mul_left _ (falling_sq (by omega) room)
      _ = (2^(s+1)*M.descFactorial s)^2 := by
        rw [mul_pow,← mul_assoc,← pow_add,← pow_mul,show s+3+(s-1)=(s+1)*2 by omega]
      _ ≤ (M^(s+1))^2 := Nat.pow_le_pow_left cap 2
      _ = _ := by rw [pow_succ M s,mul_pow,mul_comm]
  by_contra! e
  have le := Nat.pow_le_pow_left e 2
  nlinarith [quadratic_lt hs]

theorem span_quadratic (hs : 4≤s) (room : 2*s≤M)
    (cap : 2^(s+1)*M.descFactorial s ≤ M^(s+1)) :
    2*2^s*M ≤ M^2 + 2^s*(s*(s-1)) := by
  have hm : 0<M := by omega
  have le := falling_linear (show s≤M by omega)
  rw [pow_succ,pow_succ M s] at cap
  apply Nat.le_of_mul_le_mul_right _ (show 0<M^s by positivity)
  nlinarith only [Nat.mul_le_mul_left (2^s) le,Nat.mul_le_mul_left M cap]

theorem span_dyadic (hs : 4≤s) (room : 2*s≤M)
    (cap : 2^(s+1)*M.descFactorial s ≤ M^(s+1)) :
    3*2^(s-1)≤M := by
  have a := span_first hs room cap
  have b := span_quadratic hs room cap
  have p := Nat.two_pow_pos s
  have first : 2^s < 2*M := by
    by_contra! e
    nlinarith only [Nat.mul_lt_mul_of_pos_left a p,Nat.mul_le_mul_left M e,b]
  have c := polynomial_le hs
  have e : 2^s=2^(s-1)*2 := by rw [← pow_succ,show s-1+1=s by omega]
  by_contra! f
  nlinarith only [b,Nat.mul_le_mul_left (2^s) c,
    Nat.mul_lt_mul_of_pos_left (show 2*M<3*2^s by omega) (show 0<2*M-2^s by omega),
    show 2*M-2^s+2^s=2*M by omega]

theorem falling_large (hs : 4≤s) (room : 2*s≤M) (size : 3*2^(s-1)≤M) :
    3*M^s≤4*M.descFactorial s := by
  have e : 2^s=2^(s-1)*2 := by rw [← pow_succ,show s-1+1=s by omega]
  have h := polynomial_le hs
  have le : 2*(s*(s-1))≤M := by rw [mul_assoc] at h;omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<M by omega)
  nlinarith only [falling_linear (show s≤M by omega),Nat.mul_le_mul_right (M^s) le]

end WordBases.Pieces.WindowPoly.Spare
