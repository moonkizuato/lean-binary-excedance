module
public import WordBases.VisibleCount

/-! Exact error control for the explicit lower bound, over the integers. -/
@[expose] public section
namespace WordBases.Pieces

def residual (m : ℕ) : ℤ := 45 * (witnesses m : ℤ) - 43 * 3^m

theorem error_step (n : ℕ) :
    residual (n+4) + 2 * residual (n+3) + 5 * residual (n+2) = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change residual (n+5) + 2 * residual (n+4) + 5 * residual (n+3) = 0
    unfold residual at *
    rw [witnesses]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ] at *
    linarith

def energy (m : ℕ) : ℤ :=
  (residual (m+1) + residual m)^2 + 4 * (residual m)^2

theorem error_identity (n : ℕ) : energy (n+2) = 897480 * 5^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have step : residual (n+4) = -2 * residual (n+3) - 5 * residual (n+2) := by
      linarith [error_step n]
    change (residual (n+4) + residual (n+3))^2 + 4 * (residual (n+3))^2 =
      897480 * 5^(n+1)
    rw [step,pow_succ (5:ℤ) n,← mul_assoc,← ih]
    change _ = ((residual (n+3) + residual (n+2))^2 + 4 * (residual (n+2))^2) * 5
    ring

theorem error_bound (m : ℕ) (large : 2≤m) :
    4 * (45 * (witnesses m : ℤ) - 43 * 3^m)^2 ≤ 897480 * 5^(m-2) := by
  rw [← error_identity, Nat.sub_add_cancel large]
  exact le_add_of_nonneg_left (sq_nonneg _)

end WordBases.Pieces
