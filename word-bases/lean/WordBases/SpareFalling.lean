module
public import WordBases.SpareChain

/-! Bounds on a falling factorial. Pairing the positive indices gives the
first bound. A first-order estimate gives the sharper bound later. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

theorem falling_range (M s : ℕ) :
    M.descFactorial s=∏ i ∈ range s, (M-i) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.descFactorial_succ,prod_range_succ,ih,mul_comm]

private theorem pair_term {i j : ℕ} (hi : i+j=s) (hm : 2*s≤M) :
    M^2 ≤ 2*((M-i)*(M-j)) := by
  have e : M-i+i=M := by omega
  have f : M-j+j=M := by omega
  nlinarith [Nat.mul_le_mul_left M hm,Nat.zero_le (i*j)]

theorem falling_sq (p : 0<s) (room : 2*s≤M) :
    (M^s)^2 ≤ 2^(s-1)*(M.descFactorial s)^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  let f (i : Fin r) := M-(i.val+1)
  have eq : M.descFactorial (r+1)=(∏ i, f i)*M := by
    rw [falling_range,prod_range_succ',Nat.sub_zero]
    exact congrArg (fun z => z*M) (Fin.prod_univ_eq_prod_range (fun i => M-(i+1)) r).symm
  have pair (i : Fin r) : M^2≤2*(f i*f i.rev) := by
    apply pair_term (s:=r+1) _ room
    rw [Fin.val_rev]
    omega
  have h := Finset.prod_le_prod (s:=univ) (fun i _ => pair i)
  have e : ∏ i : Fin r, f i.rev=∏ i, f i := Equiv.prod_comp Fin.revPerm f
  rw [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,prod_mul_distrib,e,← pow_mul,mul_comm 2, pow_mul] at h
  rw [eq,show r.succ-1=r by omega,pow_succ M r,mul_pow,mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by rw [sq (∏ i, f i)];exact h)

theorem falling_linear (h : s≤M) :
    2*M*M^s ≤ 2*M*M.descFactorial s + s*(s-1)*M^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have a := Nat.mul_le_mul_right (M-s) (ih (by omega))
    have b : M-s+s=M := by omega
    have c : (s+1-1)=s := by omega
    have d : s*(s-1)+s=s*s := by
      cases s with
      | zero => simp
      | succ r => simp only [Nat.add_sub_cancel];ring
    rw [Nat.descFactorial_succ,pow_succ,c]
    nlinarith only [a,congrArg (fun z => 2*z*M*M^s) b,congrArg (fun z => z*M*M^s) d,
      Nat.mul_le_mul_right (s*(s-1)*M^s) (show M-s≤M by omega)]

end WordBases.Pieces.WindowPoly.Spare
