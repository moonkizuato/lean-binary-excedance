module
public import WordBases.SpareMean

/-! Compare the integer mean bound with the endpoint product in each
interval of consecutive powers of two. The small starting values are exact. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

variable {r : ℕ}

private theorem rate (hs : 4≤s) : 4^s≤2^(s-2)*3^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [show s+1-2=s-2+1 by omega,pow_succ,pow_succ,pow_succ]
    nlinarith [Nat.zero_le (4^s)]

private theorem base_exp (hs : 7≤s) : (s+1)*(s-1)≤2^(s-1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [show s+1-1=s-1+1 by omega,pow_succ]
    have e : s-1+1=s := by omega
    nlinarith

private theorem base_mean (hs : 6≤s) :
    ((s+1)*(s-1))^s ≤ 2^(s-2)*9*(2^s)^(s-2) := by
  rcases hs.eq_or_lt with eq|lt
  · subst s;decide
  calc
    _ ≤ (2^(s-1))^s := Nat.pow_le_pow_left (base_exp lt) _
    _ = 2^(s-2)*4*(2^s)^(s-2) := by
      rw [← pow_mul,← pow_mul,show 4=(2:ℕ)^2 by decide,← pow_add,← pow_add]
      congr 1
      have := show s=s-2+2 by omega
      have := show s-1=s-2+1 by omega
      nlinarith
    _ ≤ _ := by gcongr;decide

private theorem up_scale (hs : 5≤s) (hr : s≤r)
    (start : ((r+1)*(s-1))^s ≤ 2^(s-2)*9*(2^r)^(s-2)) (v : ℕ) (rv : r≤v) :
    ((v+1)*(s-1))^s ≤ 2^(s-2)*9*(2^v)^(s-2) := by
  induction v, rv using Nat.le_induction with
  | base => exact start
  | succ v hv ih =>
    have e : (v+1+1)*(s-1)*3 ≤ (v+1)*(s-1)*4 := by nlinarith
    apply Nat.le_of_mul_le_mul_right _ (show 0<3^s by positivity)
    calc
      _ = ((v+1+1)*(s-1)*3)^s := (mul_pow _ _ _).symm
      _ ≤ ((v+1)*(s-1)*4)^s := Nat.pow_le_pow_left e _
      _ = ((v+1)*(s-1))^s*4^s := mul_pow _ _ _
      _ ≤ (2^(s-2)*9*(2^v)^(s-2))*(2^(s-2)*3^s) :=
        Nat.mul_le_mul ih (rate (by omega))
      _ = _ := by rw [pow_succ (2:ℕ) v,mul_pow];ring

theorem dyadic (hs : 5≤s) (hm : 3*2^(s-1)≤M) (hr : s≤r) (bound : 2^r≤M) :
    ((r+1)*(s-1))^s ≤ 2^(s-2)*9*M^(s-2) := by
  by_cases br : r=5
  · have bs : s=5 := by omega
    subst s r
    calc
      _ ≤ 2^(5-2)*9*(3*2^(5-1))^(5-2) := by decide
      _ ≤ _ := by gcongr
  suffices ((r+1)*(s-1))^s ≤ 2^(s-2)*9*(2^r)^(s-2) from
    this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))
  by_cases bs : s=5
  · subst s
    exact up_scale (by decide) (r:=6) (by decide) (by decide) r (by omega)
  exact up_scale hs le_rfl (base_mean (by omega)) r hr

end WordBases.Pieces.WindowPoly.Spare
