module
public import WordBases.ShiftCount

/-! With exactly two heavy words, expansion down the first column gives
a square completion of all light rows by a single integral row. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Double
open SequenceProofs Finset Matrix
variable {n q m u y a b : ℕ}


def high (q y : ℕ) (i : Fin (q+1)) : ℤ := (y.choose (i.val+2):ℤ)

def small (e : Fin q → ℕ) (v : Fin (q+1) → ℤ) : Matrix (Fin (q+1)) (Fin (q+1)) ℤ :=
  Matrix.of (Fin.cons v (fun i j => ((e i).choose (j.val+1):ℤ)))

def big (e : Fin q → ℕ) (a b : ℕ) : Matrix (Fin (q+2)) (Fin (q+2)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons (a:ℤ) (high q a)) (Fin.cons (Fin.cons (b:ℤ) (high q b))
    (fun i => Fin.cons (0:ℤ) (fun j => ((e i).choose (j.val+1):ℤ)))))

theorem small_rows (e : Fin q → ℕ) (v) : Spare.Rows (small e v) e := by
  intro i j
  simp [small]

theorem update (e : Fin q → ℕ) (v w : Fin (q+1) → ℤ) :
    (small e v).updateRow 0 w=small e w := by
  ext i j
  cases i using Fin.cases <;> simp [small,updateRow_apply]

theorem linear (e : Fin q → ℕ) (a b : ℤ) (v w : Fin (q+1) → ℤ) :
    (small e (a • v+b • w)).det=a*(small e v).det+b*(small e w).det := by
  rw [← update e v (a • v+b • w),det_updateRow_add,det_updateRow_smul,
    det_updateRow_smul,update,update]

def join (q a b : ℕ) := (a:ℤ) • high q b + (-(b:ℤ)) • high q a

theorem expand (e : Fin q → ℕ) (a b : ℕ) :
    (big e a b).det=(small e (join q a b)).det := by
  have r0 : (big e a b).submatrix Fin.succ Fin.succ=small e (high q b) := by
    ext i j
    cases i using Fin.cases <;> simp [big,small]
  have r1 : (big e a b).submatrix (Fin.succ (0 : Fin (q+1))).succAbove Fin.succ =
      small e (high q a) := by
    ext i j
    cases i using Fin.cases <;>
      simp [big,small]
  rw [det_succ_column_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.succAbove_zero,r0,r1,
    join,linear]
  simp [big]

end WordBases.Pieces.WindowPoly.Path.Shift.Double
