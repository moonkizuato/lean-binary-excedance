module
public import WordBases.SpareTests

/-! Complete the Pascal rows to their full width with an identity block
under the new columns. No change to the determinant is involved. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

variable {y : Fin n → ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}

def extra (s : ℕ) (y : Fin n → ℕ) : Matrix (Fin (n+1)) (Fin s) ℤ :=
  Matrix.of fun i j => (Fin.cons 0 (fun r => ((y r).choose (n+1+j.val+1):ℤ)) :
    Fin (n+1) → ℤ) i

def pad (s : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (y : Fin n → ℕ) :
    Matrix (Fin (n+1+s)) (Fin (n+1+s)) ℤ :=
  (fromBlocks A (extra s y) 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem pad_det (s : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (y : Fin n → ℕ) :
    (pad s A y).det=A.det := by
  rw [pad,det_submatrix_equiv_self,det_fromBlocks_zero₂₁,det_one,mul_one]

theorem Rows.pad_row (h : Rows A y) (s : ℕ) (i : Fin n) (j : Fin (n+1+s)) :
    pad s A y (i.succ.castAdd s) j=((y i).choose (j.val+1):ℤ) := by
  cases j using Fin.addCases
  · rw [pad,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_castAdd,fromBlocks_apply₁₁,h,Fin.val_castAdd]
  rw [pad,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
    fromBlocks_apply₁₂,extra,Matrix.of_apply,Fin.cons_succ,Fin.val_natAdd]

theorem pad_tail (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (y : Fin n → ℕ)
    (i : Fin s) (j) : pad s A y (Fin.natAdd (n+1) i) j =
      if Fin.natAdd (n+1) i=j then 1 else 0 := by
  cases j using Fin.addCases with
  | left j =>
    have ne : Fin.natAdd (n+1) i ≠ j.castAdd s := by
      simp only [ne_eq,Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd]
      omega
    rw [pad,submatrix_apply,finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_castAdd,
      fromBlocks_apply₂₁,Matrix.zero_apply,ite_eq_right ne]
  | right j =>
    rw [pad,submatrix_apply,finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₂₂,Matrix.one_apply]
    simp only [(Fin.natAdd_injective s (n+1)).eq_iff]

def label (i : Fin M) := i.val+1

theorem label_ok (i : Fin M) : 0<label i ∧ label i≤M := by unfold label;omega

theorem label_inj : Function.Injective (label (M:=M)) :=
  fun _ _ h => Fin.ext (Nat.add_right_cancel h)

def fullScale (N s : ℕ) : Fin (N+s) → ℤ :=
  Fin.append (fun _ => 1) (fun i : Fin s => ((N+s).choose (N+i.val+1):ℤ))

theorem scale_prod (N s : ℕ) : (∏ i, fullScale N s i)=(scale (N+s) s:ℤ) := by
  rw [Fin.prod_univ_add,scale,Nat.cast_prod]
  simp only [fullScale,Fin.append_left,Fin.append_right,prod_const_one,one_mul]
  have rev := Equiv.prod_comp (Fin.revPerm (n:=s))
    (fun i => ((N+s).choose i.val:ℤ))
  rw [← rev]
  apply prod_congr rfl
  intro i _
  change ((N+s).choose (N+i.val+1):ℤ)=(N+s).choose i.rev.val
  rw [Fin.val_rev,Nat.choose_symm_of_eq_add (n:=N+s) (a:=N+i.val+1)
    (b:=s-(i.val+1)) (by omega)]

end WordBases.Pieces.WindowPoly.Spare
