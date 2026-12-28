module
public import WordBases.ShiftDoubleEval

/-! Forward differences beyond the last initial node have fixed sign.
Their magnitudes are products of two increasing binomial coefficients. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Double
open SequenceProofs Finset Matrix
variable {n q m u y a b : ℕ}


def sign (n u : ℕ) := (-1:ℤ)^n*(-1:ℤ)^u

def slope (n u y : ℕ) := y.choose u * (y-u-1).choose (n-u)

theorem sign_abs (n u : ℕ) : (sign n u).natAbs=1 := by simp [sign,Int.natAbs_mul]

theorem difference (n u y : ℕ) :
    value (n+1) u (y+1)-value (n+1) u y =
      (value n u (y+1)-value n u y) + (y.choose n:ℤ)*coeff n u := by
  rw [value,value,sum_range_succ,sum_range_succ,Nat.choose_succ_succ']
  change _ = ((∑ i ∈ range n, ((y+1).choose (i+1):ℤ)*coeff i u) -
    (∑ i ∈ range n, (y.choose (i+1):ℤ)*coeff i u)) + _
  push_cast
  ring

theorem diff_formula (hu : u≤n) (hy : u<y) :
    value (n+1) u (y+1)-value (n+1) u y=sign n u * (slope n u y:ℤ) := by
  induction n,hu using Nat.le_induction with
  | base =>
    have zero (x) : value u u x=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [coeff,Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
    rw [difference,zero,zero]
    simp [sign,slope,coeff,mul_comm]
  | succ n le ih =>
    have t := Nat.choose_mul (n:=y) (show u≤n+1 by omega)
    have g : y.choose (n+1)*(n+1).choose u =
        y.choose u*((y-u-1).choose (n-u)+(y-u-1).choose (n+1-u)) := by
      rw [t]
      have c := Nat.choose_succ_succ' (y-u-1) (n-u)
      rw [show y-u-1+1=y-u by omega,show n-u+1=n+1-u by omega] at c
      rw [c,add_comm]
    rw [difference,ih]
    simp only [sign,slope,coeff,pow_succ,Nat.cast_mul]
    have lift := congrArg (fun i : ℕ => (i:ℤ)) g
    simp only [Nat.cast_add,Nat.cast_mul] at lift
    calc
      _ = (-1:ℤ)^n*(-1:ℤ)^u*((y.choose u:ℤ)*((y-u-1).choose (n-u):ℤ) -
          (y.choose (n+1):ℤ)*((n+1).choose u:ℤ)) := by ring
      _ = _ := by rw [lift];ring

theorem slope_mono (n u : ℕ) (h : a≤b) : slope n u a ≤ slope n u b := by
  exact Nat.mul_le_mul (Nat.choose_le_choose _ h) (Nat.choose_le_choose _ (by omega))

theorem slope_initial (hu : u≤n) : slope n u (n+1)=(n+1).choose u := by
  rw [slope,show n+1-u-1=n-u by omega,Nat.choose_self,mul_one]

end WordBases.Pieces.WindowPoly.Path.Shift.Double
