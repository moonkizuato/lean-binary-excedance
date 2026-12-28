module
public import WordBases.NearLists
public import SequenceProofs.Concatenation

/-! Ordinary coordinates on an arbitrary diagonal block. The same
integer triangular change of basis works at every offset. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows RowPoly Finset Polynomial
variable {m n : ℕ}

noncomputable def ordinary (m : ℕ) (W : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (R (W i)).coeff (m+j.val+1)

private noncomputable def transform (m i j : ℕ) : ℤ :=
  (-1:ℤ)^(m+i+1) * (rising (m+i+1)).coeff (m+j+1)

private theorem transform_upper (m i j : ℕ) (h : i<j) : transform m i j=0 := by
  rw [transform,rising_coeff,Nat.stirlingFirst_eq_zero_of_lt (by omega)]
  simp

private theorem sign (i : ℕ) : ((-1:ℤ)^i)^2=1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,show (-1:ℤ)^2=1 by decide,one_pow]

private theorem transform_det (m n : ℕ) :
    (Matrix.of fun i j : Fin n => transform m i.val j.val).det^2=1 := by
  rw [lower_det _ (transform_upper m),← prod_pow]
  have a (i : ℕ) : (transform m i i)^2=1 := by
    rw [transform,rising_coeff,Nat.stirlingFirst_self,Nat.cast_one,mul_one,sign]
  simp only [a,prod_const_one]

private theorem coefficients (x j : ℕ) (h : wt x<m+n) :
    (R x).coeff (m+j+1) = (-1:ℤ)^(wt x+1) *
      ∑ t ∈ range n, (B x (m+t+1):ℤ)*transform m t j := by
  rw [expansion,finsetSum_coeff]
  simp only [coeff_C_mul]
  have extend : (∑ r ∈ range (wt x+2), beta x r * (rising r).coeff (m+j+1)) =
      ∑ r ∈ range (m+1+n), beta x r * (rising r).coeff (m+j+1) := by
    apply sum_subset (range_mono (by omega))
    intro i _ p
    rw [mem_range] at p
    rw [beta_above (by omega : wt x+1 < i),zero_mul]
  rw [extend,sum_range_add]
  have early : (∑ r ∈ range (m+1), beta x r * (rising r).coeff (m+j+1))=0 := by
    apply sum_eq_zero
    intro i p
    rw [mem_range] at p
    rw [rising_coeff,Nat.stirlingFirst_eq_zero_of_lt (by omega)]
    simp
  rw [early,zero_add,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [show m+1+t=m+t+1 by omega,beta,transform,pow_add]
  ring

private theorem factor (m : ℕ) (W : Fin n → ℕ) (h : ∀ i, wt (W i)<m+n) :
    ordinary m W = Matrix.diagonal (fun i => (-1:ℤ)^(wt (W i)+1)) *
      (Tiles.diagonal m W * Matrix.of fun i j => transform m i.val j.val) := by
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_apply]
  change (R (W i)).coeff (m+j.val+1) = (-1:ℤ)^(wt (W i)+1) *
    ∑ t : Fin n, (B (W i) (m+t.val+1):ℤ)*transform m t.val j.val
  rw [Fin.sum_univ_eq_sum_range (fun t => (B (W i) (m+t+1):ℤ)*transform m t j.val)]
  exact coefficients _ _ (h i)

theorem same_det (m : ℕ) (W : Fin n → ℕ) (h : ∀ i, wt (W i)<m+n) :
    (ordinary m W).det^2 = (Tiles.diagonal m W).det^2 := by
  rw [factor m W h]
  simp only [Matrix.det_mul,Matrix.det_diagonal,mul_pow,← prod_pow,sign,
    prod_const_one,one_mul,transform_det,mul_one]

theorem add_one (m : ℕ) (W : Fin n → ℕ) :
    ordinary (m+1) (fun i => 2*W i+1) = ordinary m W := by
  ext i j
  simp only [ordinary,Matrix.of_apply,R_odd,coeff_X_mul]
  rw [show m+1+j.val=m+j.val+1 by omega]

theorem lift_det (m : ℕ) (W : Fin n → ℕ) (h : ∀ i, wt (W i)<m+n) :
    (Tiles.diagonal (m+1) (fun i => 2*W i+1)).det^2 = (Tiles.diagonal m W).det^2 := by
  have t (i : Fin n) : wt (2*W i+1)<m+1+n := by rw [wt_odd]; have := h i; omega
  rw [← same_det _ _ t,add_one, same_det _ _ h]

end WordBases.Pieces.WindowPoly
