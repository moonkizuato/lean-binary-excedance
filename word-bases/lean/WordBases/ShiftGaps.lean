module
public import WordBases.ShiftCut

/-! The all-offset formula. Nonzero entries below the slope sit on
disjoint intervals, followed by m signed binomial rows. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {e : Fin q → ℕ} {t : Fin (k+m) → ℕ} {y : Fin (k+1) → ℕ}

def gapEntry (y : Fin (k+1) → ℕ) (i : Fin (k+1)) (x : ℕ) : ℤ :=
  if x=0 then (lengthAt y i:ℤ) else if x ∈ interval y i then 1 else 0

def reduced (q : ℕ) (u : Layout k m) (y : Fin (k+1) → ℕ) (t : Fin (k+m) → ℕ) :
    Matrix (Fin (k+m+1)) (Fin (k+m+1)) ℤ :=
  Matrix.of fun i j => Sum.elim (fun r => gapEntry y r (key t j))
    (fun l : Fin m => entry (q+(k+1)+l.val) (key t j)) (u i)

theorem gap_sum (hy : StrictMono y) (i) (x : ℕ) :
    (∑ r, diff (k+1) i r*ramp (y r) x)=gapEntry y i x := by
  let A : Matrix (Fin (k+1)) (Fin (k+1)) ℤ := Matrix.of fun r _ => ramp (y r) x
  change (diff (k+1)*A) i 0=_
  cases i using Fin.cases with
  | zero =>
    rw [leave_first]
    simp [A,gapEntry,ramp,lengthAt,interval,prev]
  | succ i =>
    rw [subtract_rows]
    have g := hy (Fin.castSucc_lt_succ (i:=i))
    simp only [A,of_apply,gapEntry,ramp,interval,prev,mem_Ico,lengthAt,Fin.cons_succ,
      Nat.cast_sub g.le]
    split_ifs <;> omega

theorem gap_det (q : ℕ) (u : Layout k m) (hy : StrictMono y) (t : Fin (k+m) → ℕ) :
    (remaining q u y t).det=(reduced q u y t).det := by
  let D : Matrix (Fin (k+1) ⊕ Fin m) (Fin (k+1) ⊕ Fin m) ℤ :=
    Matrix.fromBlocks (diff (k+1)) 0 0 1
  let A : Matrix (Fin (k+1) ⊕ Fin m) (Fin (k+m+1)) ℤ :=
    Matrix.of fun i j => lower (q+(k+1)) y i (key t j)
  have eq : (D.submatrix u u) * remaining q u y t = reduced q u y t := by
    change (D.submatrix u u) * A.submatrix u id = _
    rw [Matrix.submatrix_mul_equiv]
    ext i j
    rw [submatrix_apply,Matrix.mul_apply,Fintype.sum_sum_type]
    simp only [id_eq,reduced,of_apply,A,D,lower]
    cases u i with
    | inl r =>
      simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,Sum.elim_inl,Matrix.zero_apply,zero_mul,
        sum_const_zero,add_zero]
      exact gap_sum hy _ _
    | inr l => simp [Matrix.one_apply]
  rw [← eq,det_mul,det_submatrix_equiv_self]
  simp [D,diff_det]

theorem window (u : Layout k m) (h : Split e t) (hy : StrictMono y)
    (hi : Bounded (q+(k+m)+1) y) :
    (Tiles.diagonal m (liftWords m e y)).det.natAbs=(reduced q u y t).det.natAbs := by
  rw [compact_window u h hi,gap_det _ _ hy]

end WordBases.Pieces.WindowPoly.Path.Shift
