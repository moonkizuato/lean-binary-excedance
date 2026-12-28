module
public import WordBases.EdgeOutside

/-! An integral arithmetic–geometric mean bound. Tangency at an integer
is enough here, so the argument uses only powers of natural numbers. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

private theorem tangent (hb : 0<b) (x : ℕ) :
    x*b^x*(b+1)^b ≤ b*b^b*(b+1)^x := by
  rcases le_total b x with h|h
  · induction x, h using Nat.le_induction with
    | base => exact le_rfl
    | succ x hx ih =>
      rw [pow_succ b x,pow_succ (b+1) x]
      calc
        _ = ((x+1)*b)*b^x*(b+1)^b := by ring
        _ ≤ (x*(b+1))*b^x*(b+1)^b := by gcongr ?_ * _ * _; nlinarith
        _ = x*b^x*(b+1)^b*(b+1) := by ring
        _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ih
  induction h using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ x hx ih =>
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b*(b+1) by positivity)
    calc
      _ = (x*(b+1))*b^(x+1)*(b+1)^b := by ring
      _ ≤ ((x+1)*b)*b^(x+1)*(b+1)^b := by gcongr ?_ * _ * _; nlinarith
      _ = (x+1)*b^(x+1)*(b+1)^b*b := by ring
      _ ≤ b*b^b*(b+1)^(x+1)*b := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem mean_bound (hb : 0<b) (f : Fin s → ℕ) (lt : ∑ i, f i<s*b) :
    ∏ i, f i < b^s := by
  have h := Finset.prod_le_prod (s:=univ) (fun i _ => tangent hb (f i))
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum,prod_const,card_univ,Fintype.card_fin,
    sum_const,smul_eq_mul] at h
  let t := ∑ i, f i
  suffices (∏ i, f i)*(b^t*(b+1)^(s*b)) < b^s*(b^t*(b+1)^(s*b)) from
    Nat.lt_of_mul_lt_mul_right this
  have z : b^(s*b)*(b+1)^t < b^t*(b+1)^(s*b) := by
    let d := s*b-t
    have e : s*b=t+d := by unfold d t;omega
    have p : 0<d := by unfold d t;omega
    rw [e,pow_add,pow_add]
    calc
      _ = b^t*(b+1)^t*b^d := by ring
      _ < b^t*(b+1)^t*(b+1)^d :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) p.ne') (by positivity)
      _ = _ := by ring
  rw [← mul_assoc]
  exact h.trans_lt (by rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left z (by positivity))

end WordBases.Pieces.WindowPoly.Spare
