module
public import WordBases.SpareProducts

/-! One bidiagonal change of columns tests either endpoint. Its determinant
is the width factorial. The first column stays fixed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

/-- Column index first, for the lower triangular transpose. -/
def bidiag (c j i : ℕ) : ℤ :=
  (if i=j then (j:ℤ)+1 else 0) +
  (if i+1=j then (j:ℤ)-c else 0)

def shift (c n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  (Matrix.of fun j i : Fin n => bidiag c j.val i.val)ᵀ

theorem shift_det (c n : ℕ) : (shift c n).det=(n.factorial:ℤ) := by
  have zero (j i) (h : j < i) : bidiag c j i=0 := by
    simp [bidiag,show i≠j by omega,show i+1≠j by omega]
  rw [shift,det_transpose,lower_det _ zero,← Fin.prod_univ_eq_prod_range,
    ← index_prod,Nat.cast_prod]
  simp [bidiag]

variable {c : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}

theorem shift_start (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (c i) :
    (A * shift c (n+1)) i 0=A i 0 := by
  have col (j : Fin (n+1)) : shift c (n+1) j 0=if j=0 then 1 else 0 := by
    simp only [shift,transpose_apply,Matrix.of_apply,bidiag,Fin.ext_iff,Fin.val_zero]
    simp
  simp [Matrix.mul_apply,col]

theorem shift_next (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (c i) (j : Fin n) :
    (A * shift c (n+1)) i j.succ =
      A i j.succ*(j.val+2:ℤ) + A i j.castSucc*((j.val:ℤ)+1-c) := by
  have col (l : Fin (n+1)) : shift c (n+1) l j.succ =
      (if l=j.succ then (j.val:ℤ)+2 else 0) +
      (if l=j.castSucc then (j.val:ℤ)+1-c else 0) := by
    simp [shift,bidiag,Fin.ext_iff,add_assoc]
  simp [Matrix.mul_apply,col,mul_add,sum_add_distrib]

theorem shifted_coeff (x c j : ℕ) :
    (x.choose (j+1):ℤ)*(j+1) + x.choose j*((j:ℤ)-c)=
      ((x:ℤ)-c)*x.choose j := by
  by_cases l : j≤x
  · have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq x j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub l,Nat.cast_add,Nat.cast_one] at e
    rw [e]
    ring
  rw [Nat.choose_eq_zero_of_lt (show x<j+1 by omega),
    Nat.choose_eq_zero_of_lt (show x<j by omega)]
  simp

def Rows (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (y : Fin n → ℕ) :=
  ∀ (i : Fin n) j, A i.succ j=((y i).choose (j.val+1):ℤ)

variable {y : Fin n → ℕ}

theorem Rows.shift_zero (h : Rows A y) (c) (i : Fin n) :
    (A * shift c (n+1)) i.succ 0=y i := by
  rw [shift_start,h]
  simp

theorem Rows.shift_step (h : Rows A y) (c) (i : Fin n) (j : Fin n) :
    (A * shift c (n+1)) i.succ j.succ=((y i:ℤ)-c)*(y i).choose (j.val+1) := by
  rw [shift_next,h,h]
  simpa [add_assoc] using shifted_coeff (y i) c (j.val+1)

end WordBases.Pieces.WindowPoly.Spare
