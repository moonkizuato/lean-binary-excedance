module
public import WordBases.ShiftGaps

/-! At the first offset, interlacing cuts give a single signed binomial
sum. The cofactor of each cut recovers its gap length with sign. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {e : Fin q → ℕ} {y t : Fin (k+1) → ℕ}

def first (k : ℕ) : Layout k 1 where
  toFun := Fin.cons (.inr 0) Sum.inl
  invFun := Sum.elim Fin.succ (fun _ => 0)
  left_inv := by intro i;cases i using Fin.cases <;> simp
  right_inv := by rintro (i|i);· simp
                  have : i=0 := Subsingleton.elim _ _
                  simp [this]

def border (q : ℕ) (y t : Fin (k+1) → ℕ) := reduced q (first k) y t

theorem corner (q) (y t : Fin (k+1) → ℕ) : border q y t 0 0=0 := by
  simp [border,reduced,first,key,entry]

theorem top_coeff (q) (y : Fin (k+1) → ℕ) (p : ∀ j, 0<t j) (i) :
    border q y t 0 i.succ=coeff (q+(k+1)) (t i) := by
  simp [border,reduced,first,key,entry,(p i).ne']

theorem indicators (q) (y : Fin (k+1) → ℕ) (p : ∀ j, 0<t j) (i j : Fin (k+1)) :
    border q y t i.succ j.succ=if t j ∈ interval y i then 1 else 0 := by
  simp [border,reduced,first,key,gapEntry,(p j).ne']

theorem minor (q) (y : Fin (k+1) → ℕ) (p : ∀ j, 0<t j) (j : Fin (k+1)) :
    (border q y t).submatrix Fin.succ j.succ.succAbove = gapMatrix y (t ∘ j.succAbove) := by
  ext r l
  cases l using Fin.cases with
  | zero =>
    rw [submatrix_apply,Fin.succ_succAbove_zero]
    simp [border,reduced,first,key,gapEntry,gapMatrix]
  | succ l =>
    rw [submatrix_apply,Fin.succ_succAbove_succ,indicators _ _ p]
    simp [gapMatrix]

def Full (y t : Fin (k+1) → ℕ) : Prop := ∀ i, t i ∈ interval y i

def alt (n t : ℕ) : ℤ := (-1:ℤ)^t*(n.choose t:ℤ)

def score (n : ℕ) (y t : Fin (k+1) → ℕ) : ℤ :=
  ∑ i, (lengthAt y i:ℤ)*alt n (t i)

theorem Full.signed (q) (hy : StrictMono y) (p : ∀ j, 0<t j) (f : Full y t) :
    (border q y t).det= -((-1:ℤ)^(q+(k+1)))*score (q+(k+1)) y t := by
  rw [det_succ_row_zero,Fin.sum_univ_succ,corner,mul_zero,zero_mul,zero_add,score,mul_sum]
  apply sum_congr rfl
  intro i _
  have fit : Fits y (t ∘ i.succAbove) i := fun j => f (i.succAbove j)
  rw [minor _ _ p,fit.signed hy,top_coeff _ _ p,Fin.val_succ,pow_succ]
  unfold coeff alt
  rcases neg_one_pow_eq_or ℤ i.val with g|g <;> rw [g] <;> ring

theorem Full.magnitude (h : Split e t) (hy : StrictMono y) (hi : Bounded (q+(k+1)+1) y)
    (f : Full y t) :
    (Tiles.diagonal 1 (liftWords 1 e y)).det.natAbs=(score (q+(k+1)) y t).natAbs := by
  rw [window (first k) h hy hi]
  change (border q y t).det.natAbs=_
  rw [f.signed _ hy (fun j => (mem_Icc.mp (h.cut j)).1)]
  simp [Int.natAbs_mul]

end WordBases.Pieces.WindowPoly.Path.Shift
