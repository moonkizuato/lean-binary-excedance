module
public import WordBases.SpareRigidity

/-! A scalar Schur complement with identity lower block. These determinant
computations also apply to empty rectangular matrices. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

theorem corner (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (block : ∀ i j : Fin n, A i.succ j.succ=if i=j then 1 else 0) :
    A.det=A 0 0-∑ j : Fin n, A 0 j.succ*A j.succ 0 := by
  let c : Fin (n+1) → ℤ := Fin.cons 1 (fun j => -A 0 j.succ)
  let B := A.updateRow 0 (∑ k, c k • A k)
  have d : B.det=A.det := by
    unfold B
    rw [det_updateRow_sum]
    simp [c]
  have zero : B 0 0=A 0 0-∑ j : Fin n, A 0 j.succ*A j.succ 0 := by
    simp [B,c,Fin.sum_univ_succ,sub_eq_add_neg]
  have rest (i : Fin n) : B 0 i.succ=0 := by
    simp [B,c,Fin.sum_univ_succ,block,mul_ite]
  have bot : B.submatrix Fin.succ Fin.succ=1 := by
    ext i j
    simp [B,block,Matrix.one_apply]
  rw [← d,Matrix.det_succ_row_zero,Finset.sum_eq_single_of_mem 0 (mem_univ _)]
  · simp [bot,zero]
  intro i _ ne
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ne
  simp [rest]

def axis (i : Fin n) (j : Fin n) : ℤ := if i=j then 1 else 0

def prepend (x : Fin (n+1) → ℤ) (P : Matrix (Fin n) (Fin (n+1)) ℤ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  Matrix.of (Fin.cons x (fun i => P i))

theorem prepend_zero (x : Fin (n+1) → ℤ) (P : Matrix (Fin n) (Fin (n+1)) ℤ) (j) :
    prepend x P 0 j=x j := by simp [prepend]

theorem prepend_succ (x : Fin (n+1) → ℤ) (P : Matrix (Fin n) (Fin (n+1)) ℤ) (i : Fin n) (j) :
    prepend x P i.succ j=P i j := by simp [prepend]

variable {P : Matrix (Fin n) (Fin (n+1)) ℤ} {Q : Matrix (Fin (n+1)) (Fin n) ℤ}

theorem diag_cofactor (h : P*Q=1) (i : Fin (n+1)) :
    (prepend (axis i) P).det * (prepend (axis i) Qᵀ).det =
      1-∑ j : Fin n, Q i j*P j i := by
  let A := prepend (axis i) P * (prepend (axis i) Qᵀ)ᵀ
  have bot (a b : Fin n) : A a.succ b.succ=if a=b then 1 else 0 := by
    have eq := congrArg (fun D : Matrix (Fin n) (Fin n) ℤ => D a b) h
    simpa only [A,Matrix.mul_apply,prepend_succ,transpose_apply,Matrix.one_apply] using eq
  have u (j : Fin n) : A 0 j.succ=Q i j := by
    simp [A,Matrix.mul_apply,prepend_zero,prepend_succ,axis,ite_mul]
  have v (j : Fin n) : A j.succ 0=P j i := by
    simp [A,Matrix.mul_apply,prepend_zero,prepend_succ,axis,mul_ite]
  have z : A 0 0=1 := by
    simp [A,Matrix.mul_apply,prepend_zero,axis]
  rw [← Matrix.det_transpose (prepend (axis i) Qᵀ),← det_mul]
  change A.det=_
  simp only [corner A bot,z,u,v]

end WordBases.Pieces.WindowPoly.Spare
