module
public import WordBases.BaseModel

/-! A quadratic invariant for the remaining two characteristic roots.
The integer parameter A need not be fixed in advance. -/
@[expose] public section
namespace WordBases.Pieces
variable {m : ℕ}

def modelError (A m : ℕ) : ℤ :=
  180 * (modelCount A m : ℤ) - ((A : ℤ)+42) * 3^m

def modelEnergy (A m : ℕ) : ℤ :=
  (modelError A (m+1) + modelError A m)^2 + 4 * (modelError A m)^2

theorem model_step (A n : ℕ) :
    modelError A (n+4)+2*modelError A (n+3)+5*modelError A (n+2)=0 := by
  induction n with
  | zero =>
    change modelError A 4+2*modelError A 3+5*modelError A 2=0
    unfold modelError
    rw [modelCount,modelCount,modelCount]
    push_cast
    ring
  | succ n ih =>
    change modelError A (n+5)+2*modelError A (n+4)+5*modelError A (n+3)=0
    unfold modelError at *
    rw [modelCount]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ] at *
    linarith

theorem model_identity (A n : ℕ) :
    modelEnergy A (n+2)=1620*(((A:ℤ)-38)^2+400)*5^n := by
  induction n with
  | zero =>
    change (modelError A 3+modelError A 2)^2+4*(modelError A 2)^2=_
    unfold modelError
    rw [modelCount,modelCount]
    push_cast
    ring
  | succ n ih =>
    have e : modelError A (n+4) = -2*modelError A (n+3)-5*modelError A (n+2) := by
      linarith [model_step A n]
    change (modelError A (n+4)+modelError A (n+3))^2+4*(modelError A (n+3))^2=
      1620*(((A:ℤ)-38)^2+400)*5^(n+1)
    rw [e,pow_succ (5:ℤ) n,← mul_assoc,← ih]
    change _ = ((modelError A (n+3)+modelError A (n+2))^2+4*(modelError A (n+2))^2)*5
    ring

theorem model_bound (A : ℕ) (size : 2≤m) :
    4 * (modelError A m)^2 ≤ 1620*(((A:ℤ)-38)^2+400)*5^(m-2) := by
  rw [← model_identity,Nat.sub_add_cancel size]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem count_bound (four : (bases 4).Finite) (tail : Ordinary) (size : 2≤m) :
    4 * (180*((allShort m).ncard:ℤ)-(((bases 4).ncard:ℤ)+42)*3^m)^2 ≤
      1620*((((bases 4).ncard:ℤ)-38)^2+400)*5^(m-2) := by
  rw [(model_total four tail size).2]
  exact model_bound _ size

end WordBases.Pieces
