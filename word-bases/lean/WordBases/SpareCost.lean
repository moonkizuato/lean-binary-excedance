module
public import WordBases.SpareSpan

/-! Combine the upper bound forced by the endpoint distances with the
lower bound on the chain of gcds. Here the variables are already folded. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

variable {x : Fin (s+1) → ℕ}

def weight (M : ℕ) (x : Fin (s+1) → ℕ) := ∏ i, x i*(M-x i)

theorem square_upper {t : ℕ} (e : t≤M) : 4*(t*(M-t)) ≤ M^2 := by
  have f : M-t+t=M := by omega
  nlinarith [sq_nonneg ((t:ℤ)-(M-t:ℕ))]

theorem Folded.cap_product (h : Folded M x) (p : (M.descFactorial s)^2 ≤ weight M x) :
    2^(s+1)*M.descFactorial s ≤ M^(s+1) := by
  have top (i) := square_upper (show x i≤M by have := h.cap i;omega)
  have c := Finset.prod_le_prod (s:=univ) (fun i _ => top i)
  rw [prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin] at c
  by_contra! e
  have g := Nat.pow_lt_pow_left e (show 2≠0 by decide)
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm (s+1),pow_mul,pow_mul] at g
  exact g.not_ge ((Nat.mul_le_mul_left _ p).trans c)

theorem Folded.mass_product (h : Folded M x) (hs : 4≤s) (room : 2*s≤M)
    (p : (M.descFactorial s)^2 ≤ weight M x) :
    9*M^(s-2) ≤ 4*∏ i : Fin s, x i.castSucc := by
  have cap := h.cap_product p
  have d := falling_large hs room (span_dyadic hs room cap)
  have top := square_upper (show x (Fin.last s)≤M by have := h.cap (Fin.last s);omega)
  have upper : 4*weight M x ≤ (∏ i : Fin s, x i.castSucc)*M^s*M^2 := by
    have c := Finset.prod_le_prod (s:=univ) (fun (i : Fin s) _ => Nat.sub_le M (x i.castSucc))
    rw [prod_const,card_univ,Fintype.card_fin] at c
    rw [weight,Fin.prod_univ_castSucc,prod_mul_distrib]
    rw [mul_left_comm 4]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ c) top
  have g := Nat.pow_le_pow_left d 2
  rw [mul_pow 4] at g
  have pos : 0<M := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M^s*M^2 by positivity)
  calc
    _ = (3*M^s)^2 := by
      rw [mul_assoc,← mul_left_comm (M^s),← pow_add,Nat.sub_add_cancel (by omega)]
      ring
    _ ≤ 16*weight M x := g.trans (Nat.mul_le_mul_left 16 p)
    _ ≤ _ := by nlinarith only [upper]

theorem Folded.too_large (h : Folded M x) (hs : 0<s) (room : 2*s<M)
    (p : (M.descFactorial s)^2 ≤ weight M x) :
    scale M s < cost M x := by
  by_cases sm : s≤4
  · apply short_contradiction h sm hs room
    intro e
    subst s
    exact span_dyadic (by decide) room.le (h.cap_product p)
  have a := span_dyadic (show 4≤s by omega) room.le (h.cap_product p)
  exact (mass (show 5≤s by omega) a (fun i : Fin s => x i.castSucc)
    (h.mass_product (by omega) room.le p)).trans_le h.lower

end WordBases.Pieces.WindowPoly.Spare
