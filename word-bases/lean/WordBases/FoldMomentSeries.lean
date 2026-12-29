module
public import WordBases.FoldPairAtom

/-! Coefficients of the displaced Jacobsthal polynomial at unit weight. The index k counts marked common cuts. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def liftRow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => f 0
  | n+2 => liftRow f (n+1) + 2*liftRow f n + f (n+1)

def coeff : ℕ → ℕ → ℕ
  | 0 => jac
  | k+1 => liftRow (coeff k)

theorem base (n) : coeff 0 n=jac n := rfl
theorem none (k) : coeff (k+1) 0=0 := by rw [coeff,liftRow]
theorem first (k) : coeff (k+1) 1=coeff k 0 := by rw [coeff,liftRow]
theorem step (k n) :
    coeff (k+1) (n+2)=coeff (k+1) (n+1)+2*coeff (k+1) n+coeff k (n+1) := by
  simp only [coeff,liftRow]

theorem more (k n) : coeff k n ≤ coeff k (n+1) := by
  cases k with
  | zero => exact jac_le _
  | succ k =>
    cases n with
    | zero => rw [none];omega
    | succ n => rw [step];omega

theorem mono (k) : Monotone (coeff k) := monotone_nat_of_le_succ (more k)

theorem sub (k n) : coeff k n ≤ coeff (k+1) (n+1) := by
  cases n with
  | zero => rw [first]
  | succ n => rw [step]; omega

theorem positive (h : k≤n) : 0 < coeff k n := by
  induction k generalizing n with
  | zero => exact jac_pos n
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact lt_of_lt_of_le (ih (by omega)) (sub k m)

theorem greater (h : 0<n) (l : k≤n+1) : coeff k n < coeff k (n+1) := by
  cases k with
  | zero => exact jac_lt h
  | succ k =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    change coeff (k+1) (m+1) < coeff (k+1) (m+2)
    have := positive (k:=k) (n:=m+1) (by omega)
    rw [step]
    omega

theorem twice_step (k n) :
    coeff (k+1) (n+3) + 2*coeff (k+1) n + coeff k (n+1) =
    2*coeff (k+1) (n+2) + coeff (k+1) (n+1) + coeff k (n+2) := by
  rw [step k (n+1),show n+1+1=n+2 by omega,step k n]
  omega

theorem twice (k n) : 2*coeff (k+1) n ≤ coeff (k+1) (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [none];omega
  | one => rw [step,first,none]; have := more k 0;omega
  | more n f g =>
    have := twice_step k n
    have g' : coeff k (n+1) ≤ coeff k (n+2) := more k (n+1)
    change 2*coeff (k+1) (n+2) ≤ coeff (k+1) (n+3)
    omega

theorem twice_lt (h : k≤n) (e : n≠1 ∨ k≠0) :
    2*coeff (k+1) n < coeff (k+1) (n+1) := by
  cases n with
  | zero =>
    rw [none]
    have := positive (k:=k+1) (n:=1) (by omega)
    omega
  | succ n =>
    cases n with
    | zero =>
      have z : k=1 := by omega
      subst k
      decide
    | succ n =>
      have := twice_step k n
      have := twice k n
      have g : coeff k (n+1)<coeff k (n+2) := greater (k:=k) (n:=n+1) (by omega) h
      change 2*coeff (k+1) (n+2)<coeff (k+1) (n+3)
      omega

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
