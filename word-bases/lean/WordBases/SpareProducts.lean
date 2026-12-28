module
public import WordBases.SpareHoles

/-! Factor the two products over the full label interval into selected and
missing positions. Every candidate chain therefore satisfies the mass bound. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

private theorem all_labels (M : ℕ) : ∏ i ∈ Icc 1 M, i=M.factorial := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [prod_Icc_succ_top (show 1≤m+1 by omega),ih,Nat.factorial_succ,mul_comm]

private theorem reverse_labels (M : ℕ) : ∏ i ∈ Icc 1 M, reflect M i=M.factorial := by
  rw [← all_labels]
  apply prod_bij' (fun i _ => reflect M i) (fun i _ => reflect M i)
    (fun _ e => reflect_mem e) (fun _ e => reflect_mem e)
    (fun _ e => reflect_twice e) (fun _ e => reflect_twice e)
  exact fun _ _ => rfl

variable {y : Fin n → ℕ} {t : Fin (s+1) → ℕ}

theorem Holes.factor (g : Holes M y t) (h : Span M y) (f : ℕ → ℕ) (width : M=n+1+s)
    (total : ∏ i ∈ Icc 1 M, f i=M.factorial) (cap : ∏ i, f (y i) ≤ (n+1).factorial) :
    M.descFactorial s ≤ ∏ i, f (t i) := by
  have a := Finset.prod_sdiff (f:=f) h.sub
  rw [← g.image,prod_image g.inj.injOn,prod_image h.inj.injOn,total] at a
  have b := Nat.factorial_mul_descFactorial (show s≤M by omega)
  rw [show M-s=n+1 by omega] at b
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (n+1))
  rw [b,← a,mul_comm]
  exact Nat.mul_le_mul_right _ cap

theorem Holes.product (g : Holes M y t) (h : Span M y) (big : n+1<M)
    (width : M=n+1+s) : (M.descFactorial s)^2 ≤ weight M (fold M ∘ t) := by
  have a := g.factor h id width (all_labels M) h.left
  have b := g.factor h (reflect M) width (reverse_labels M) h.right
  rw [sq]
  refine (Nat.mul_le_mul a b).trans (le_of_eq ?_)
  rw [← prod_mul_distrib,weight]
  apply prod_congr rfl
  intro i _
  have := g.limits h big i
  simp only [id_eq,Function.comp_apply,fold,reflect,ite_eq_right (show t i≠M by omega)]
  rcases le_total (t i) (M-t i) with e|e
  · rw [min_eq_left e]
  rw [min_eq_right e,show M-(M-t i)=t i by omega,mul_comm]

theorem Holes.excess (g : Holes M y t) (h : Span M y) (big : n+1<M) (width : M=n+1+s) :
    scale M s < cost M (fold M ∘ t) :=
  (g.folded h big).too_large (by omega) (by have := h.diameter;omega)
    (g.product h big width)

end WordBases.Pieces.WindowPoly.Spare
