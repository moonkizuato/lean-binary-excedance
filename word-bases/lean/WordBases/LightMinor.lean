module
public import WordBases.SkippedMinor

/-! One relative weight one and all other relative weights maximal. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset Matrix
variable {n : ℕ}

/-- The first row is supported in the last two columns. -/
def lightRow (n : ℕ) (a b : ℤ) (j : Fin (n+2)) :=
  if j.val=n+1 then a else if j.val=n then b else 0

def lightArray (k : Fin (n+1) → ℕ) (a b : ℤ) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℤ :=
  Matrix.of (Fin.cons (lightRow n a b) (fun i j => ((k i+1).choose (j.val+1):ℤ)))

private theorem light_last (k : Fin (n+1) → ℕ) (a b : ℤ) :
    (lightArray k a b).submatrix Fin.succ (Fin.last (n+1)).succAbove =
      pascalWindow k := by
  ext i j
  simp [lightArray,pascalWindow]

private theorem light_previous (k : Fin (n+1) → ℕ) (a b : ℤ) :
    (lightArray k a b).submatrix Fin.succ (Fin.last n).castSucc.succAbove =
      skipped k := by
  ext i j
  simp only [Matrix.submatrix_apply,lightArray,Matrix.of_apply,Fin.cons_succ,skipped]
  by_cases p : j=Fin.last n
  · rw [p,Matrix.updateCol_self,Fin.succAbove_castSucc_self,Fin.val_succ,Fin.val_last,beyond]
  have u : j.castSucc < (Fin.last n).castSucc :=
    Fin.castSucc_lt_castSucc_iff.mpr (lt_of_le_of_ne (Fin.le_last _) p)
  rw [Matrix.updateCol_ne p,Fin.succAbove_of_castSucc_lt _ _ u]
  rfl

theorem light_det (k : Fin (n+1) → ℕ) (a b : ℤ) :
    (lightArray k a b).det = (-1:ℤ)^n *
      (b*(skipped k).det-a*(pascalWindow k).det) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_castSucc,
    sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
  · rw [light_previous,light_last]
    simp only [lightArray,Matrix.of_apply,Fin.cons_zero,lightRow,Fin.val_castSucc,
      Fin.val_last,ite_true,ite_eq_right (show n≠n+1 by omega)]
    rw [pow_succ]
    ring
  intro j _ ne
  have t : j.val≠n := fun eq => ne (Fin.ext eq)
  have u : j.val≠n+1 := by omega
  simp only [lightArray,Matrix.of_apply,Fin.cons_zero,lightRow,Fin.val_castSucc,
    ite_eq_right t,ite_eq_right u,mul_zero,zero_mul]

theorem light_scale (k : Fin (n+1) → ℕ) (a b : ℤ) :
    ((n:ℤ)+2)*(lightArray k a b).det =
      (-1:ℤ)^n*(pascalWindow k).det*(b*excess k-((n:ℤ)+2)*a) := by
  rw [light_det]
  calc
    _ = (-1:ℤ)^n*(b*(((n:ℤ)+2)*(skipped k).det) -
      ((n:ℤ)+2)*a*(pascalWindow k).det) := by ring
    _ = _ := by rw [← skip_minor];ring

theorem light_abs (k : Fin (n+1) → ℕ) (a b : ℤ) (u : (lightArray k a b).det^2=1) :
    n+2=volume k*(b*excess k-((n:ℤ)+2)*a).natAbs := by
  have e := congrArg Int.natAbs (light_scale k a b)
  have sg : ((-1:ℤ)^n).natAbs=1 := by simp
  have d : (lightArray k a b).det.natAbs=1 := by
    rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at u
    rcases u with t|t <;> rw [t.1] <;> decide
  have c : ((n:ℤ)+2).natAbs=n+2 := by
    rw [show (n:ℤ)+2=↑(n+2) by push_cast;ring,Int.natAbs_natCast]
  simpa only [Int.natAbs_mul,c,sg,d,one_mul,mul_one,volume] using e

end WordBases.Pieces.WindowPoly
