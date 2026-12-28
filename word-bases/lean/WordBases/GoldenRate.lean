module
public import WordBases.GoldenTotal

/-! Integral comparison with any positive rational below the golden ratio. A small, explicit increase in the rational absorbs the overhead of the fixed strips. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Golden
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {N A E U R D X Y Z P : ℕ}

theorem double_le (h : a^2≤a*b+b^2) : a≤2*b := by
  by_contra! l
  nlinarith

theorem fib_lower (h : a^2≤a*b+b^2) (m : ℕ) : a^m ≤ b^m*Nat.fib (m+2) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [show Nat.fib 3=2 by decide,mul_comm] using double_le h
  | more m f g =>
    have v := Nat.mul_le_mul_left b g
    have u := Nat.mul_le_mul_left (b^2) f
    calc
      _ = a^m*a^2 := pow_add _ _ _
      _ ≤ a^m*(a*b+b^2) := Nat.mul_le_mul_left _ h
      _ = b*a^(m+1)+b^2*a^m := by rw [pow_succ];ring
      _ ≤ _ := Nat.add_le_add v u
      _ = _ := by
        rw [Nat.fib_add_two (n:=m+2),show m+1+2=m+2+1 by omega,pow_add b m 2,pow_succ]
        ring

theorem raise_ratio (lt : a^2<a*b+b^2) (defn : d=3*a^2+1) :
    (a*(d+1))^2 ≤ a*(d+1)*(b*d)+(b*d)^2 := by
  have e : a^2+1≤a*b+b^2 := by omega
  have f := Nat.mul_le_mul_right (d^2) e
  have g := Nat.mul_le_mul_right d (show 3*a^2≤d by omega)
  have j := Nat.mul_le_mul_left (a^2) (show 1≤d by omega)
  nlinarith [Nat.zero_le (a*b*d)]

theorem reserve (hd : 0<d) (room : d*r≤m) :
    d^m*2^r≤(d+1)^m := by
  obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le room
  subst m
  calc
    _ = (2*d^d)^r*d^u := by rw [mul_pow,← pow_mul,pow_add];ring
    _ ≤ ((d+1)^d)^r*(d+1)^u :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Sparse.gain hd) _)
        (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [← pow_mul,pow_add]

theorem absorb (lt : a^2<a*b+b^2) (d0 : d=3*a^2+1) (room : d*(r+r)≤m)
    (dim : n=m+r) (small : n<2^r) (ha : 0<a) :
    n*a^n < b^n*Nat.fib (m+2) := by
  have hd : 0<d := by omega
  have up := fib_lower (raise_ratio lt d0) m
  rw [mul_pow,mul_pow] at up
  have z : a^m * 2^(r+r) ≤ b^m * Nat.fib (m+2) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<d^m by positivity)
    calc
      _ = a^m*(d^m*2^(r+r)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (reserve hd room)).trans up
      _ = _ := by ring
  calc
    n*a^n < 2^r*a^n := Nat.mul_lt_mul_of_pos_right small (by positivity)
    _ = 2^r*(a^m*a^r) := by rw [dim,pow_add]
    _ ≤ 2^r*(a^m*(2*b)^r) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (double_le lt.le) _))
    _ = a^m*2^(r+r)*b^r := by rw [pow_add,mul_pow];ring
    _ ≤ _ := Nat.mul_le_mul_right _ z
    _ = _ := by rw [dim,pow_add];ring

end WordBases.Pieces.WindowPoly.Path.Shift.Golden
