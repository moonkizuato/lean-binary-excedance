module
public import WordBases.ShiftPower

/-! A weighted binomial estimate and the central coefficient bound
exclude every folded index at least 640. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


theorem weighted (h : s≤t) : 8^s*t.choose s ≤ 9^t := by
  rw [show 9=(8:ℕ)+1 by decide,add_pow]
  have v := Finset.single_le_sum (f:=fun i => (8:ℕ)^i*1^(t-i)*↑(t.choose i))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h))
  simpa only [one_pow,mul_one,Nat.cast_id] using v

theorem decay (h : 640≤t) (c : 8*t≤9*s) :
    (2*t+2)^3*9^(2*t) < 4^t*32^s := by
  have e := Nat.pow_lt_pow_left (exponential h) (show 3≠0 by decide)
  have b : (10^3:ℕ)*9^18 ≤ 4^9*32^8*9^3 := by decide +kernel
  have f : ((2*t+2)^3*9^(2*t))^9 < (4^t*32^s)^9 := by
    apply lt_of_mul_lt_mul_right _ (show 0≤(9^t)^3 from Nat.zero_le _)
    calc
      _ = ((2*t+2)^9*9^t)^3 * (9^18)^t := by
        simp only [mul_pow,← pow_mul];ring
      _ < (10^t)^3 * (9^18)^t := Nat.mul_lt_mul_of_pos_right e (by positivity)
      _ = (10^3*9^18)^t := by rw [mul_pow,← pow_mul,mul_comm t 3,pow_mul]
      _ ≤ (4^9*32^8*9^3)^t := Nat.pow_le_pow_left b _
      _ = (4^t)^9*32^(8*t)*(9^t)^3 := by
        simp only [mul_pow,← pow_mul];ring
      _ ≤ (4^t)^9*32^(9*s)*(9^t)^3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) c))
      _ = _ := by rw [mul_pow,← pow_mul (32:ℕ),mul_comm s 9]
  exact (Nat.pow_lt_pow_iff_left (by decide)).mp f

theorem Test.bound (g : Test n r s t) : t<640 := by
  by_contra! h
  have a := g.down le_rfl g.cap
  have b := (decay h (narrow a h).le).not_ge
  apply b
  have v := Nat.four_pow_le_two_mul_add_one_mul_centralBinom t
  rw [Nat.centralBinom] at v
  have w := Nat.pow_le_pow_left (weighted g.st.le) 2
  calc
    _ ≤ (2*t+2)*((2*t+2)^2*(t.choose s)^2*2^s)*32^s :=
      Nat.mul_le_mul_right _ (v.trans (Nat.mul_le_mul (by omega) a.product))
    _ = (2*t+2)^3*(8^s*t.choose s)^2 := by
      rw [mul_pow,← pow_mul,mul_comm s 2,pow_mul (8:ℕ)]
      rw [show (8:ℕ)^2=2*32 by decide,mul_pow]
      ring
    _ ≤ (2*t+2)^3*(9^t)^2 := Nat.mul_le_mul_left _ w
    _ = _ := by rw [← pow_mul,mul_comm t 2]

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
