module
public import WordBases.PathGaps

/-! In the cofactor expansion only an order-preserving configuration can
survive. The omitted gap and its length are recovered uniquely. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {y : Fin (k+1) → ℕ} {t : Fin k → ℕ} {r : Fin (k+1)}

/-- Each successive cut lies in the successive gap, skipping r. -/
def Fits (y : Fin (k+1) → ℕ) (t : Fin k → ℕ) (r : Fin (k+1)) : Prop :=
  ∀ j, t j ∈ interval y (r.succAbove j)

theorem Fits.strict (hy : StrictMono y) (f : Fits y t r) : StrictMono t := by
  intro i j h
  have a := Fin.strictMono_succAbove r h
  exact lt_of_not_ge fun e => a.not_ge (located hy (f j) (f i) e)

theorem Fits.unique {s : Fin (k+1)} (hy : StrictMono y) (f : Fits y t r) (g : Fits y t s) :
    r=s := by
  by_contra ne
  obtain ⟨j,e⟩ := Fin.exists_succAbove_eq ne
  exact Fin.succAbove_ne r j ((unique_location hy (f j) (g j)).trans e)

private theorem ordered_id (a : Equiv.Perm (Fin k)) (h : StrictMono a) (i : Fin k) :
    a i=i := by
  have left (j) : j≤a j := sorted_bound (k:=fun l => (a l).val) h j
  have right (j) : j≤a.symm j := by
    apply sorted_bound (k:=fun l => (a.symm l).val)
    intro u v uv
    show a.symm u < a.symm v
    rwa [← h.lt_iff_lt,a.apply_symm_apply,a.apply_symm_apply]
  exact le_antisymm (by simpa using right (a i)) (left i)

def cofactor (y : Fin (k+1) → ℕ) (t : Fin k → ℕ) (r : Fin (k+1)) :=
  (gapMatrix y t).submatrix r.succAbove Fin.succ

theorem Fits.pivots (hy : StrictMono y) (f : Fits y t r) : cofactor y t r=1 := by
  ext i j
  simp only [cofactor,submatrix_apply,gapMatrix,Matrix.of_apply,Fin.cons_succ,Matrix.one_apply]
  by_cases eq : i=j
  · simp [eq,f j]
  have ne : t j ∉ interval y (r.succAbove i) :=
    fun hit => eq (Fin.succAbove_right_injective (unique_location hy hit (f j)))
  simp [ne,eq]

theorem fits_of_cofactor (hy : StrictMono y) (ht : StrictMono t)
    (good : (cofactor y t r).det≠0) : Fits y t r := by
  rw [Matrix.det_apply'] at good
  obtain ⟨σ,_,prod⟩ := exists_ne_zero_of_sum_ne_zero good
  have live (j) : t j ∈ interval y (r.succAbove (σ j)) := by
    have e := (prod_ne_zero_iff.mp (right_ne_zero_of_mul prod)) j (mem_univ _)
    by_contra bad
    simp [cofactor,gapMatrix,bad] at e
  have inc : StrictMono σ := by
    intro i j ij
    have le := located hy (live i) (live j) (ht ij).le
    have lt := lt_of_le_of_ne le (fun e =>
      ij.ne (σ.injective (Fin.succAbove_right_injective e)))
    exact (Fin.strictMono_succAbove r).lt_iff_lt.mp lt
  intro j
  simpa only [ordered_id σ inc j] using live j

theorem Fits.signed (hy : StrictMono y) (f : Fits y t r) :
    (gapMatrix y t).det=(-1:ℤ)^r.val * (lengthAt y r:ℤ) := by
  rw [Matrix.det_succ_column_zero,sum_eq_single_of_mem r (mem_univ _)]
  · have p := f.pivots hy
    unfold cofactor at p
    rw [p,Matrix.det_one,mul_one]
    simp [gapMatrix]
  intro i _ ne
  have z : (cofactor y t i).det=0 := by
    by_contra g
    exact ne (Fits.unique hy (fits_of_cofactor hy (f.strict hy) g) f)
  unfold cofactor at z
  rw [z,mul_zero]

theorem no_fit (hy : StrictMono y) (ht : StrictMono t) (bad : ¬∃ r, Fits y t r) :
    (gapMatrix y t).det=0 := by
  rw [Matrix.det_succ_column_zero]
  apply sum_eq_zero
  intro i _
  have z : (cofactor y t i).det=0 := by
    by_contra g
    exact bad ⟨i,fits_of_cofactor hy ht g⟩
  unfold cofactor at z
  rw [z,mul_zero]

theorem gap_iff (hy : StrictMono y) (ht : StrictMono t) {a : ℕ} (pos : 0<a) :
    (gapMatrix y t).det.natAbs=a ↔ ∃ r, Fits y t r ∧ lengthAt y r=a := by
  by_cases p : ∃ r, Fits y t r
  · obtain ⟨r,f⟩ := p
    rw [f.signed hy,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
    refine ⟨fun e => ⟨r,f,e⟩,?_⟩
    rintro ⟨s,g,e⟩
    rwa [f.unique hy g]
  rw [no_fit hy ht p,Int.natAbs_zero]
  exact iff_of_false (by omega) (fun ⟨i,f,_⟩ => p ⟨i,f⟩)

end WordBases.Pieces.WindowPoly.Path
