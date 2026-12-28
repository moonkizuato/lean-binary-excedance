module
public import WordBases.SpareDyadic

/-! For five or more excess positions the two endpoint conditions alone
force a product larger than the binomial scaling factor. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

def scale (M s : ℕ) := ∏ i : Fin s, M.choose i.val

theorem scale_sq (M s : ℕ) : scale M s ^ 2 ≤ M^((s-1)*s) := by
  have rev := Equiv.prod_comp (Fin.revPerm (n:=s)) (fun i => M.choose i.val)
  rw [scale,sq]
  nth_rw 1 [← rev]
  rw [← prod_mul_distrib]
  change (∏ i : Fin s, M.choose i.rev.val * M.choose i.val) ≤ _
  calc
    _ ≤ ∏ _i : Fin s, M^(s-1) := by
      apply Finset.prod_le_prod
      intro i _
      have h := Nat.mul_le_mul (Nat.choose_le_pow M i.rev.val) (Nat.choose_le_pow M i.val)
      rw [← pow_add,Fin.val_rev,show s-(i.val+1)+i.val=s-1 by omega] at h
      exact h
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,pow_mul]

theorem exponent_bound (hs : 5≤s) {l : ℕ} (h : 2^l≤scale M s) :
    2*l < s*((M.log2+1)*(s-1)) := by
  have eq := Nat.pow_le_pow_left h 2
  rw [← pow_mul,mul_comm l 2] at eq
  have lt := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=M))
    (show (s-1)*s≠0 by exact (Nat.mul_pos (by omega) (by omega)).ne')
  rw [← pow_mul,show (M.log2+1)*((s-1)*s)=s*((M.log2+1)*(s-1)) by ring] at lt
  exact lt_of_not_ge fun c => (eq.trans (scale_sq M s)).not_gt
    (lt.trans_le (Nat.pow_le_pow_right (by decide) c))

theorem mass (hs : 5≤s) (hm : 3*2^(s-1)≤M) (f : Fin s → ℕ)
    (weight : 9*M^(s-2) ≤ 4*∏ i, f i) :
    scale M s < 2^(∑ i, f i) := by
  by_contra! small
  have sum := exponent_bound hs small
  have base : 2^s≤M := by
    have e : 2^s=2^(s-1)*2 := by rw [← pow_succ,show s-1+1=s by omega]
    omega
  have hr : s≤M.log2 := le_of_not_gt fun e =>
    Nat.lt_log2_self.not_ge ((Nat.pow_le_pow_right (by decide) e).trans base)
  have pos : 0<(M.log2+1)*(s-1) := Nat.mul_pos (by omega) (by omega)
  have lt := mean_bound pos (fun i => 2*f i) (by rw [← Finset.mul_sum];exact sum)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at lt
  have big := dyadic hs hm hr (Nat.log2_self_le (by have := Nat.two_pow_pos s;omega))
  apply (lt.trans_le big).not_ge
  calc
    _ = 2^(s-2)*(9*M^(s-2)) := by ring
    _ ≤ 2^(s-2)*(4*∏ i, f i) := Nat.mul_le_mul_left _ weight
    _ = _ := by rw [← mul_assoc,show 4=(2:ℕ)^2 by decide,← pow_add,show s-2+2=s by omega]

end WordBases.Pieces.WindowPoly.Spare
