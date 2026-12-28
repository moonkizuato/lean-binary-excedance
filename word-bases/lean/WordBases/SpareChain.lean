module
public import WordBases.SpareShort

/-! The chain of adjacent gcds exceeds the entire binomial scaling factor.
The longer chains use the product bound derived from both endpoints. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

def cost (M : ℕ) (x : Fin (s+1) → ℕ) :=
  ∏ i : Fin s, link M (x i.castSucc) (x i.succ)

structure Folded (M : ℕ) (x : Fin (s+1) → ℕ) : Prop where
  mono : Monotone x
  low : ∀ i, 2≤x i
  cap : ∀ i, 2*x i≤M
  third : ∀ i, 2 ≤ i.val → 3≤x i

variable {x : Fin (s+1) → ℕ}

theorem Folded.lower (h : Folded M x) :
    2^(∑ i : Fin s, x i.castSucc) ≤ cost M x := by
  rw [← prod_pow_eq_pow_sum,cost]
  apply Finset.prod_le_prod
  intro i _
  exact link_pow (lt_of_lt_of_le (show 0<2 by decide) (h.low _))
    (h.mono (Fin.castSucc_lt_succ (i:=i)).le) (h.cap _)

private theorem scale_three (M : ℕ) : 2*scale M 3 ≤ M^3 := by
  have a := Nat.descFactorial_le_pow M 2
  rw [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 2=2 by decide] at a
  simp only [scale,Fin.prod_univ_three,Fin.val_zero,Nat.choose_zero_right,Fin.val_one,one_mul,
    Nat.choose_one_right]
  change 2*(M*M.choose 2) ≤ M^3
  nlinarith [Nat.mul_le_mul_left M a]

private theorem scale_four (M : ℕ) : 12*scale M 4 ≤ M^6 := by
  have a := Nat.descFactorial_le_pow M 3
  rw [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 3=6 by decide] at a
  have e : scale M 4=scale M 3 * M.choose 3 := by
    rw [scale,Fin.prod_univ_castSucc,scale]
    rfl
  rw [e]
  calc
    _ = (2*scale M 3)*(6*M.choose 3) := by ring
    _ ≤ M^3*M^3 := Nat.mul_le_mul (scale_three M) a
    _ = _ := by ring

theorem short_contradiction (h : Folded M x) (small : s≤4) (p : 0<s) (big : 2*s<M)
    (four : s=4 → 24≤M) : scale M s < cost M x := by
  by_contra! e
  interval_cases s
  · have l := h.lower
    simp [scale] at e
    simp only [Fin.sum_univ_one] at l
    have pw := Nat.pow_lt_pow_right (show 1<2 by decide)
      (show 0<x (Fin.castSucc (0 : Fin 1)) from lt_of_lt_of_le (show 0<2 by decide) (h.low _))
    omega
  · have l := two_links (h.low 0) (h.mono (show (0 : Fin 3)≤1 by decide))
      (h.mono (show (1 : Fin 3)≤2 by decide)) (h.cap _)
    rw [cost,Fin.prod_univ_two,scale,Fin.prod_univ_two] at e
    simp only [Fin.val_zero,Nat.choose_zero_right,Fin.val_one,one_mul,Nat.choose_one_right] at e
    have w : link M (x 0) (x 1)*link M (x 1) (x 2) ≤ M := e
    rw [mul_assoc 5] at l
    have g := Nat.le_mul_of_pos_right (4*M^2) (Nat.two_pow_pos (x 0-2))
    nlinarith
  · have l := three_links (h.low 0) (h.mono (show (0 : Fin 4)≤1 by decide))
      (h.mono (show (1 : Fin 4)≤2 by decide)) (h.mono (show (2 : Fin 4)≤3 by decide)) (h.cap _)
    rw [cost,Fin.prod_univ_three] at e
    have w : 4*M^4 ≤ 25*scale M 3 := l.trans (Nat.mul_le_mul_left _ e)
    have pos : 0<M^3 := pow_pos (by omega) _
    nlinarith [scale_three M,show 7≤M by omega,Nat.mul_le_mul_right (M^3) (show 7≤M by omega)]
  have l := four_links (h.low 0) (h.mono (show (0 : Fin 5)≤1 by decide))
    (h.mono (show (1 : Fin 5)≤2 by decide)) (h.third 2 (by decide))
    (h.mono (show (2 : Fin 5)≤3 by decide)) (h.mono (show (3 : Fin 5)≤4 by decide)) (h.cap _)
  rw [cost,Fin.prod_univ_four] at e
  have w : M^7 ≤ 200*scale M 4 := l.trans (Nat.mul_le_mul_left _ e)
  have pos : 0<M^6 := pow_pos (by omega) _
  nlinarith [scale_four M,Nat.mul_le_mul_right (M^6) (four rfl)]

end WordBases.Pieces.WindowPoly.Spare
