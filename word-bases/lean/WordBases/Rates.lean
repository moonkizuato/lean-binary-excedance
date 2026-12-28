module
public import WordBases.LowerGrowth
public import WordBases.UpperGrowth

/-! Strict separation of rational growth rates, entirely over naturals. -/
@[expose] public section
namespace WordBases.Pieces
variable {p q t j L : ℕ}

private theorem perturb (p d : ℕ) (hd : 1≤d) (large : 3*p^2+3*p+1 ≤ d) :
    (p*d+1)^3 ≤ (p^3+1)*d^3 := by
  have h : d ≤ d^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hd
  calc
    _ = p^3*d^3 + (3*p^2*d^2 + 3*p*d + 1) := by ring
    _ ≤ p^3*d^3 + (3*p^2*d^2 + 3*p*d^2 + 1*d^2) := by
      rw [one_mul]
      exact Nat.add_le_add_left (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) (hd.trans h)) _
    _ = p^3*d^3+(3*p^2+3*p+1)*d^2 := by ring
    _ ≤ p^3*d^3+d*d^2 := Nat.add_le_add_left (Nat.mul_le_mul_right _ large) _
    _ = _ := by ring

theorem higher_test (hq : 1≤q) (extra : p^3 < p^2*q+p*q^2+t*q^3) :
    ∃ a b : ℕ, 1≤a ∧ 1≤b ∧ p*b<a*q ∧ a^3≤a^2*b+a*b^2+t*b^3 := by
  let d := 3*p^2+3*p+1
  have hd : 1≤d := by unfold d;omega
  refine ⟨p*d+1,q*d,by omega,Nat.mul_pos hq hd,?_,?_⟩
  · rw [add_mul,one_mul, mul_assoc p d q,mul_comm d q]
    omega
  calc
    _ ≤ (p^3+1)*d^3 := perturb p d hd le_rfl
    _ ≤ (p^2*q+p*q^2+t*q^3)*d^3 := Nat.mul_le_mul_right _ extra
    _ = (p*d)^2*(q*d)+(p*d)*(q*d)^2+t*(q*d)^3 := by ring
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) 2))
      (Nat.mul_le_mul_right _ (Nat.le_succ _))) le_rfl

theorem beats_all {x y : ℕ} (pos : 1≤x) (larger : x<y) (C : ℕ) :
    ∀ n≥C*x, x^n*C < y^n := by
  have bern (n : ℕ) : x^n*(x+n) ≤ y^n*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = x^n*((x+n)*x+x) := by ring
        _ ≤ x^n*((x+n)*x+(x+n)) := Nat.mul_le_mul_left _
          (Nat.add_le_add_left (Nat.le_add_right _ _) _)
        _ = x^n*(x+n)*(x+1) := by ring
        _ ≤ y^n*x*y := Nat.mul_le_mul ih larger
        _ = _ := by ring
  intro n hn
  apply lt_of_not_ge
  intro h
  have z := (bern n).trans (Nat.mul_le_mul_right x h)
  rw [mul_assoc (x^n) C x] at z
  have := Nat.le_of_mul_le_mul_left z (pow_pos pos n)
  omega

end WordBases.Pieces
