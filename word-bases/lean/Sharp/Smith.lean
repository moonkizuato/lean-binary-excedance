module

public import Sharp.Attainment

/-! Integral diagonalization after putting the all-ones words first.
The same change of basis, transposed, works on the other side. -/
@[expose] public section

namespace Sharp
open SequenceProofs SequenceProofs.Mirror Matrix Finset

variable {m n p : ℕ}

def rect (m : ℕ) (Y : Fin n → ℕ) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun i j => (row (Y i) j.val : ℤ)

def cross (X : Fin n → ℕ) (Y : Fin p → ℕ) : Matrix (Fin n) (Fin p) ℤ :=
  Matrix.of fun a b => (a329369 (splice (X a) (Y b)) : ℤ)

def factors (m : ℕ) : Fin m → ℤ := fun i => scale i.val

theorem cross_formula (X : Fin n → ℕ) (Y : Fin p → ℕ) (h : ∀ i, wt (X i) < m) :
    cross X Y = rect m X * diagonal (factors m) * (rect m Y)ᵀ := by
  ext a b
  rw [cross, of_apply, splice_eq _ _ (le_max_right m (Y b).size), pairing]
  have he : (∑ i ∈ range m, scale i * row (X a) i * row (Y b) i) =
      ∑ i ∈ range (max m (Y b).size + 1), scale i * row (X a) i * row (Y b) i := by
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    rw [row_vanish ((h a).trans_le (Nat.le_of_not_gt hi)),mul_zero,zero_mul]
  rw [← he, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, transpose_apply]
  simp only [rect,of_apply,factors,Nat.cast_mul]
  ring

def full (m : ℕ) (Y : Fin n → ℕ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℤ :=
  fromBlocks (cross (ones m) (ones m)) (cross (ones m) Y) (cross Y (ones m)) (cross Y Y)

def basis (m : ℕ) (Y : Fin n → ℕ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℤ :=
  fromBlocks (prefixMatrix (ones m)) 0 (rect m Y) 1

def smithDiagonal (m n : ℕ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℤ :=
  diagonal (Sum.elim (factors m) (fun _ => 0))

theorem full_factor (Y : Fin n → ℕ) (h : ∀ i, wt (Y i) < m) :
    full m Y = basis m Y * smithDiagonal m n * (basis m Y)ᵀ := by
  have h0 : ∀ i, wt (ones m i) < m := by
    intro i
    rw [ones,wt_mersenne]
    exact i.isLt
  rw [full,cross_formula _ _ h0,cross_formula _ _ h0,cross_formula _ _ h,
    cross_formula _ _ h, basis,smithDiagonal,← fromBlocks_diagonal,fromBlocks_transpose,
    fromBlocks_multiply,fromBlocks_multiply]
  have he : rect m (ones m) = prefixMatrix (ones m) := rfl
  simp [he]

theorem basis_det (m : ℕ) (Y : Fin n → ℕ) : (basis m Y).det = 1 := by
  rw [basis,det_fromBlocks_zero₁₂,ones_det,det_one,one_mul]

/-- The nonzero entries form a divisibility chain by scale_dvd. -/
theorem smith_form (Y : Fin n → ℕ) (h : ∀ i, wt (Y i) < m) :
    ∃ P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℤ,
      P.det = 1 ∧ P * full m Y * Pᵀ = smithDiagonal m n := by
  let B := basis m Y
  have hd : B.det = 1 := basis_det m Y
  have hi : B.adjugate * B = 1 := by rw [adjugate_mul, hd, one_smul]
  refine ⟨B.adjugate,by rw [det_adjugate,hd,one_pow],?_⟩
  rw [full_factor Y h]
  change B.adjugate * (B * smithDiagonal m n * Bᵀ) * B.adjugateᵀ = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.transpose_mul, hi, transpose_one, Matrix.mul_one]

end Sharp
