module
public import WordBases.ShiftRows

/-! Complete a rectangular Pascal block by coordinate rows. They preserve
the determinant and turn into the required high differences. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {L : ℕ}

def rowEquiv (size : n+m=L) : Fin n ⊕ Fin m ≃ Fin L :=
  finSumFinEquiv.trans (finCongr size)

def pad (size : n+m=L) (f : Fin n → ℕ → ℤ) : Matrix (Fin L) (Fin L) ℤ :=
  Matrix.of fun i j => Sum.elim (fun r => f r j.val)
    (fun l : Fin m => if n+l.val=j.val then (1:ℤ) else 0) ((rowEquiv size).symm i)

theorem pad_row (size : n+m=L) (f : Fin n → ℕ → ℤ) (i : Fin n) (j : Fin L) :
    pad size f (rowEquiv size (.inl i)) j=f i j.val := by
  simp [pad]

theorem pad_high (size : n+m=L) (f : Fin n → ℕ → ℤ) (i : Fin m) (j : Fin L) :
    pad size f (rowEquiv size (.inr i)) j=if n+i.val=j.val then 1 else 0 := by
  simp [pad]

theorem pad_det (size : n+m=L) (f : Fin n → ℕ → ℤ) :
    (pad size f).det=(Matrix.of fun i (j : Fin n) => f i j.val).det := by
  let B : Matrix (Fin n) (Fin m) ℤ := Matrix.of fun i j => f i (n+j.val)
  have eq : (pad size f).submatrix (rowEquiv size) (rowEquiv size) =
      Matrix.fromBlocks (Matrix.of fun i (j : Fin n) => f i j.val) B 0 1 := by
    ext i j
    cases i <;> cases j
    · rw [submatrix_apply,pad_row];rfl
    · rw [submatrix_apply,pad_row];rfl
    · rename_i i j
      rw [submatrix_apply,pad_high,fromBlocks_apply₂₁,Matrix.zero_apply]
      change (if n+i.val=j.val then _ else _)=_
      rw [ite_eq_right (by omega)]
    rename_i i j
    rw [submatrix_apply,pad_high,fromBlocks_apply₂₂,Matrix.one_apply]
    change (if n+i.val=n+j.val then _ else _)=_
    simp [Fin.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self (rowEquiv size),eq,det_fromBlocks_zero₂₁,det_one,mul_one]

theorem pad_high_axes (size : n+m=L) (f : Fin n → ℕ → ℤ) (i : Fin m) (j : Fin L) :
    (pad size f * axes L) (rowEquiv size (.inr i)) j=entry (n+i.val) j.val := by
  let r : Fin L := ⟨n+i.val,by omega⟩
  rw [Matrix.mul_apply,sum_eq_single_of_mem r (mem_univ _)]
  · rw [pad_high,ite_eq_left (by rfl),one_mul];rfl
  intro u _ ne
  rw [pad_high,ite_eq_right (fun e => ne (Fin.ext e.symm)),zero_mul]

theorem pad_low_axes (size : n+m=L) (f : Fin n → ℕ → ℤ) (i : Fin n) (j : Fin L) :
    (pad size f * axes L) (rowEquiv size (.inl i)) j=∑ a : Fin L, f i a.val * axes L a j := by
  rw [Matrix.mul_apply]
  simp only [pad_row]

end WordBases.Pieces.WindowPoly.Path.Shift
