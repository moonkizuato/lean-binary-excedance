module
public import WordBases.Join

/-! All words in the raised family can have the same Hamming weight. -/
@[expose] public section
namespace WordBases
open SequenceProofs RisingRows Finset

variable {m n : ℕ}

/-- The linear coefficient of the ordinary polynomial, expressed in T coordinates. -/
private def alt (i : ℕ) : ℤ := (-1:ℤ)^i*i.factorial
private def low (n m : ℕ) := ∑ i ∈ range (m+1), (row n i:ℤ) * alt i

private theorem alt_succ (i : ℕ) : alt (i+1) = -((i+1:ℕ):ℤ)*alt i := by
  unfold alt
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  ring

private theorem low_odd (h : wt n ≤ m) : low (2*n+1) (m+1) = 0 := by
  let f (i : ℕ) := (row n i:ℤ) * alt (i+1)
  let g (i : ℕ) := (row (2*n+1) i:ℤ)*alt i
  have eq (i : ℕ) : g (i+1) = f i - f (i+1) := by
    unfold f g
    rw [row_odd_succ, Nat.cast_add,Nat.cast_mul,alt_succ (i+1)]
    push_cast; ring
  change ∑ i ∈ range (m+1+1), g i = 0
  rw [sum_range_succ' g]
  simp_rw [eq]
  rw [sum_range_sub' f]
  unfold g f
  rw [row_vanish (show wt n < m+1 by omega),row_odd_zero]
  simp [alt]

theorem first_ones (n : ℕ) : row (2^n-1) 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < 2^n := Nat.two_pow_pos _
    rw [show 2^(n+1)-1 = 2*(2^n-1)+1 by rw [pow_succ']; omega,row_odd_zero,ih]

private theorem low_even (a n : ℕ) (ha : wt a ≤ n) : low (2*a) n = row a 0 := by
  have t := low_odd (m:=n) ha
  rw [low, sum_range_succ' _ (n+1)] at t
  have step (i : ℕ) :
      (row (2*a+1) (i+1) : ℤ) * alt (i+1) = -((row (2*a) i:ℤ) * alt i) := by
    rw [row_even_odd, Nat.cast_mul, alt_succ]; ring
  simp_rw [step] at t
  rw [row_odd_zero,sum_neg_distrib,show alt 0=1 by decide] at t
  change ∑ i ∈ range (n+1), (row (2*a) i:ℤ) * alt i = (row a 0:ℤ)
  omega

private def cut (i j : ℕ) : ℤ :=
  if j=0 then alt i else if i=j then 1 else 0

private def cutMat (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  Matrix.of fun i j => cut i.val j.val

private theorem cut_det (n : ℕ) : (cutMat n).det = 1 := by
  rw [cutMat,lower_det cut]
  · exact prod_eq_one fun i _ => by cases i <;> simp [cut,alt]
  · intro i j hij
    simp [cut, show j≠0 by omega,show i≠j by omega]

private theorem first_col (W : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    (Sharp.prefixMatrix W * cutMat n) i 0 = low (W i) n := by
  rw [Matrix.mul_apply]
  simp only [Sharp.prefixMatrix, Sharp.sub,Sharp.rows,cutMat,cut,Matrix.of_apply,Fin.val_zero,
    ite_true]
  exact Fin.sum_univ_eq_sum_range (fun j => (row (W i) j : ℤ) * alt j) (n+1)

private theorem rest_col (W : Fin (n+1) → ℕ) (i : Fin (n+1)) (j : Fin n) :
    (Sharp.prefixMatrix W * cutMat n) i j.succ = row (W i) (j.val+1) := by
  have he (x : Fin (n+1)) : x.val = j.val+1 ↔ x = j.succ := Fin.val_inj (a:=x) (b:=j.succ)
  rw [Matrix.mul_apply]
  simp only [Sharp.prefixMatrix, Sharp.sub,Sharp.rows,cutMat,cut,Matrix.of_apply,Fin.val_succ,
    Nat.succ_ne_zero,ite_false, he]
  simp

/-- Put an even word first and append one to the other words. -/
def prependEven (a : ℕ) (W : Fin n → ℕ) : Fin (n+1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) (2*a) (fun i => 2*W i + 1)

theorem prepend_zero (a : ℕ) (W : Fin n → ℕ) : prependEven a W 0 = 2*a := by
  simp [prependEven]

theorem prepend_succ (a : ℕ) (W : Fin n → ℕ) (i : Fin n) :
    prependEven a W i.succ = 2*W i+1 := by simp [prependEven]

theorem prepend_det (a : ℕ) (W : Fin n → ℕ) (ha : wt a ≤ n) (h : ∀ i, wt (W i) < n) :
    (Sharp.prefixMatrix (prependEven a W)).det =
      (row a 0:ℤ) * (Sharp.prefixMatrix W).det := by
  let M := Sharp.prefixMatrix (prependEven a W) * cutMat n
  have e : M.submatrix (0:Fin (n+1)).succAbove (0:Fin (n+1)).succAbove = highBlock W 1 := by
    ext i j
    simp only [M,Matrix.submatrix_apply, Fin.succAbove_zero, rest_col, prepend_succ,highBlock,
      Matrix.of_apply]
    rw [show appendOnes (W i) 1 = 2*W i+1 by unfold appendOnes; rw [pow_one]; omega,
      Nat.add_comm 1]
  have head : M 0 0 = (row a 0:ℤ) := by unfold M; rw [first_col,prepend_zero,low_even a n ha]
  have back : M.det = (Sharp.prefixMatrix (prependEven a W)).det := by
    unfold M
    rw [Matrix.det_mul,cut_det,mul_one]
  rw [← back,Matrix.det_succ_column M 0,sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [head,e,high_det W h, Fin.val_zero, zero_add,pow_zero,one_mul]
  · intro i _ hi
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hi
    rw [Fin.succAbove_zero]
    have hz : M j.succ 0 = 0 := by
      unfold M
      rw [first_col,prepend_succ]
      cases n with
      | zero => exact Fin.elim0 j
      | succ n => exact low_odd (Nat.le_of_lt_succ (h j))
    rw [hz,mul_zero,zero_mul]

/-- Adjoin 1^n 0, and append a one to each old word. -/
def raiseAll (W : Fin n → ℕ) : Fin (n+1) → ℕ := prependEven (2^n-1) W

theorem raise_head (W : Fin n → ℕ) : raiseAll W 0 = 2*(2^n-1) := prepend_zero _ W

theorem raise_succ (W : Fin n → ℕ) (i : Fin n) : raiseAll W i.succ = 2*W i+1 :=
  prepend_succ _ W i

theorem raise_det (W : Fin n → ℕ) (h : ∀ i, wt (W i) < n) :
    (Sharp.prefixMatrix (raiseAll W)).det = (Sharp.prefixMatrix W).det := by
  rw [raiseAll,prepend_det _ _ (wt_mersenne n).le h,first_ones,Nat.cast_one,one_mul]

theorem raise_unit {W : Fin n → ℕ} (h : Sharp.IsUnitFamily W) :
    Sharp.IsUnitFamily (raiseAll W) := by
  refine ⟨?_,by rw [raise_det W h.1,h.2]⟩
  intro i
  cases i using Fin.cases with
  | zero => rw [raise_head,wt_even,wt_mersenne]; omega
  | succ j => rw [raise_succ,wt_odd]; exact Nat.succ_lt_succ (h.1 j)

theorem raise_same {W : Fin (n+1) → ℕ} (h : ∀ i, wt (W i) = n) :
    ∀ i, wt (raiseAll W i) = n+1 := by
  intro i
  cases i using Fin.cases with
  | zero => rw [raise_head,wt_even,wt_mersenne]
  | succ j => rw [raise_succ,wt_odd,h]

theorem raise_odd (W : Fin n → ℕ) (a : ℕ) :
    2*a+1 ∈ codes (raiseAll W) ↔ a ∈ codes W := by
  simp only [codes, mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,h⟩
    cases i using Fin.cases with
    | zero => rw [raise_head] at h; omega
    | succ j => rw [raise_succ] at h; exact ⟨j, by omega⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j.succ,raise_succ W j⟩

theorem raise_injective {W U : Fin n → ℕ} (h : codes (raiseAll W) = codes (raiseAll U)) :
    codes W = codes U := by
  ext a
  rw [← raise_odd,← raise_odd U,h]

end WordBases
