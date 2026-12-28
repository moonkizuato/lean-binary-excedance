module

public import Sharp
public import SequenceProofs.RisingExpansion

/-!
# Two equivalent integer matrices

Append zero through m-1 trailing zeros and read column zero. This common
evaluation matrix factors over the original array and over the rising array.
The all-ones staircase calibrates the determinants of the two change matrices.
-/
@[expose] public section
namespace WordBases
open Finset SequenceProofs RowPoly RisingRows

variable {m : ℕ}

/-- Block counts, starting with the first block. -/
def blockMatrix (W : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => (B (W i) (j.val+1) : ℤ)

theorem B_two (n : ℕ) : B n 2 = n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b with
    | false => rw [Nat.bit_false, B_even, ih]
    | true => rw [Nat.bit_true, B_odd, ih, B_one]

private def shift : ℕ → ℕ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | k+1, 0 => shift k 0
  | k+1, i+1 => (i+2:ℤ) * shift k (i+1) + (i+1:ℤ)*(i+2:ℤ)*shift k i

private theorem shift_zero {k i : ℕ} (h : k < i) : shift k i = 0 := by
  induction k generalizing i with
  | zero => simp [shift, Nat.ne_of_gt h]
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i => simp [shift, ih (show k < i+1 by omega), ih (show k < i by omega)]

private theorem shift_pos (k : ℕ) : 0 < shift k k := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    rw [shift,shift_zero (show k < k+1 by omega), mul_zero,zero_add]
    positivity

private theorem on_triangle (n k : ℕ) :
    (row (2^k*n) 0 : ℤ) = ∑ i ∈ range (k+1), (row n i : ℤ) * shift k i := by
  induction k generalizing n with
  | zero => simp [shift]
  | succ k ih =>
    rw [pow_succ, mul_assoc, ih]
    simp only [row_even, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    let u (i : ℕ) := (row n i : ℤ) * (i+1:ℤ) * shift k i
    let v (i : ℕ) := (row n (i+1) : ℤ) * ((i+1:ℤ)*(i+2:ℤ)) * shift k i
    have split : (∑ i ∈ range (k+1), ((i:ℤ)+1) *
        ((row n i : ℤ)+((i:ℤ)+2)*row n (i+1)) * shift k i) =
        (∑ i ∈ range (k+1), u i) + ∑ i ∈ range (k+1), v i := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
      unfold u v; ring
    have pad : (∑ i ∈ range (k+1), u i) = ∑ i ∈ range (k+2), u i := by
      rw [sum_range_succ u (k+1)]
      simp [u,shift_zero (show k < k+1 by omega)]
    rw [split, pad, sum_range_succ' u, sum_range_succ' (fun i => (row n i:ℤ) * shift (k+1) i)]
    rw [add_right_comm, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      unfold u v
      rw [shift]
      push_cast
      ring
    · simp [u,shift]

/-- Determinant of a triangular truncation of one fixed array. -/
theorem lower_det (a : ℕ → ℕ → ℤ) (h : ∀ i j, i < j → a i j = 0) (m : ℕ) :
    (Matrix.of fun i j : Fin m => a i.val j.val).det =
      ∏ i ∈ range m, a i i := by
  induction m with
  | zero => simp
  | succ m ih =>
    let M := Matrix.of fun i j : Fin (m+1) => a i.val j.val
    let t := Fin.last m
    have e : M.submatrix t.succAbove t.succAbove =
        Matrix.of fun i j : Fin m => a i.val j.val := by
      ext i j
      simp [M,t]
    change M.det = _
    rw [Matrix.det_succ_column M t, sum_eq_single_of_mem t (mem_univ _)]
    · rw [e, ih, pow_add, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, prod_range_succ]
      exact mul_comm _ _
    · intro i _ hi
      have lt : i.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun z => hi (Fin.ext z))
      have hz : M i t = 0 := h i.val m lt
      rw [hz,mul_zero,zero_mul]

private def SMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => shift j.val i.val

private theorem S_ne (m : ℕ) : (SMat m).det ≠ 0 := by
  rw [← Matrix.det_transpose]
  change (Matrix.of fun i j : Fin m => shift i.val j.val).det ≠ 0
  rw [lower_det shift (fun _ _ h => shift_zero h)]
  exact prod_ne_zero_iff.mpr fun i _ => (shift_pos i).ne'

theorem block_ones (m : ℕ) : (blockMatrix (Sharp.ones m)).det = 1 := by
  let a (i j : ℕ) : ℤ := B (2^i-1) (j+1)
  have h : ∀ i j, i < j → a i j = 0 := by
    intro i j hij
    unfold a
    rw [B_above (by rw [wt_mersenne]; omega), Nat.cast_zero]
  change (Matrix.of fun i j : Fin m => a i.val j.val).det = 1
  rw [lower_det a h]
  simp [a,B_ones,Nat.stirlingSecond_self]

private def weightSign (n : ℕ) := (-1:ℤ)^(wt n)

private def v (i k : ℕ) : ℤ :=
  (-1:ℤ)^i * ((i+1:ℤ)^k) * (i+1).factorial

private def VMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => v i.val j.val

private theorem on_blocks (n k : ℕ) (h : wt n < m) :
    (row (2^k*n) 0 : ℤ) = weightSign n *
      ∑ i ∈ range m, (B n (i+1) : ℤ) * v i k := by
  rw [row_first, ← R_at_one, expansion, wt_shift, Polynomial.eval_finsetSum,
      sum_range_succ' _ (wt n+1), beta_empty, map_zero, zero_mul, Polynomial.eval_zero, add_zero, mul_sum]
  have cut : (∑ i ∈ range (wt n+1), weightSign n * ((B n (i+1) : ℤ) * v i k)) =
      ∑ i ∈ range m, weightSign n * ((B n (i+1) : ℤ) * v i k) := by
    apply sum_subset (range_mono h)
    intro i _ hi
    have hi' := not_lt.mp (mt mem_range.mpr hi)
    rw [B_above (show wt n+1 < i+1 by omega), Nat.cast_zero, zero_mul, mul_zero]
  rw [← cut]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, rising_at_one, beta, wt_shift, B_shift,
      show wt n+1+(i+1) = wt n + i + 2 by omega, pow_add,
      show (-1:ℤ)^2 = 1 by decide, pow_add]
  unfold weightSign v
  push_cast
  ring

private theorem factor (W : Fin m → ℕ) (h : ∀ i, wt (W i) < m) :
    Sharp.prefixMatrix W * SMat m =
      Matrix.diagonal (fun i => weightSign (W i)) * (blockMatrix W * VMat m) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_apply]
  change (∑ a : Fin m, (row (W i) a.val : ℤ) * shift j.val a.val) =
    weightSign (W i) * ∑ a : Fin m, (B (W i) (a.val+1) : ℤ) * v a.val j.val
  rw [Fin.sum_univ_eq_sum_range (fun a => (row (W i) a : ℤ) * shift j.val a),
      Fin.sum_univ_eq_sum_range (fun a => (B (W i) (a+1) : ℤ) * v a j.val),
      ← on_blocks _ _ (h i), on_triangle]
  symm
  apply sum_subset (range_mono j.isLt)
  intro a _ ha
  have := not_lt.mp (mt mem_range.mpr ha)
  rw [shift_zero (show j.val < a by omega),mul_zero]

private theorem squared (W : Fin m → ℕ) (h : ∀ i, wt (W i) < m) :
    (Sharp.prefixMatrix W).det ^ 2 * (SMat m).det ^ 2 =
      (blockMatrix W).det ^ 2 * (VMat m).det ^ 2 := by
  have e := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => M.det ^ 2) (factor W h)
  have s (i : Fin m) : (weightSign (W i))^2 = 1 := by
    rw [weightSign, ← pow_mul, Nat.mul_comm, pow_mul, show (-1:ℤ)^2 = 1 by decide,one_pow]
  simp only [Matrix.det_mul, Matrix.det_diagonal, mul_pow, ← prod_pow, s, prod_const_one,
    one_mul] at e
  exact e

/-- For all arities the two arrays give the same squared determinant. -/
theorem det_block (W : Fin m → ℕ) (h : ∀ i, wt (W i) < m) :
    (Sharp.prefixMatrix W).det ^ 2 = (blockMatrix W).det ^ 2 := by
  have cal := squared (Sharp.ones m) (fun i => by
    rw [Sharp.ones,wt_mersenne]; exact i.isLt)
  rw [Sharp.ones_det,block_ones,one_pow,one_mul,one_mul] at cal
  apply mul_right_cancel₀ (pow_ne_zero 2 (S_ne m))
  rw [squared W h,cal]

theorem unit_iff_blocks (W : Fin m → ℕ) :
    Sharp.IsUnitFamily W ↔ (∀ i, wt (W i) < m) ∧ (blockMatrix W).det ^ 2 = 1 := by
  exact and_congr_right fun h => by rw [det_block W h]

end WordBases
