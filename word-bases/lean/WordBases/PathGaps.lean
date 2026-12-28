module
public import WordBases.PathCuts

/-! Successive differences of heavy rows turn an unused edge into the
indicator of the unique interval containing it, if any. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

def prev (y : Fin (k+1) → ℕ) : Fin (k+1) → ℕ := Fin.cons 0 (fun j => y j.castSucc)

def lengthAt (y : Fin (k+1) → ℕ) (i : Fin (k+1)) := y i - prev y i

def interval (y : Fin (k+1) → ℕ) (i : Fin (k+1)) := Ico (prev y i) (y i)

def gapMatrix (y : Fin (k+1) → ℕ) (t : Fin k → ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
  Matrix.of fun i => Fin.cons (lengthAt y i : ℤ)
    (fun j => if t j ∈ interval y i then 1 else 0)

def delta (i j : ℕ) : ℤ := (if i=j then 1 else 0) - (if i=j+1 then 1 else 0)

def diff (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => delta i.val j.val

theorem diff_det (n : ℕ) : (diff n).det=1 := by
  rw [diff,lower_det delta]
  · simp [delta]
  intro i j h
  simp [delta,h.ne,show i≠j+1 by omega]

theorem subtract_rows (A : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (i : Fin k) (j : Fin (k+1)) :
    (diff (k+1)*A) i.succ j=A i.succ j-A i.castSucc j := by
  rw [Matrix.mul_apply]
  have a (r : Fin (k+1)) : diff (k+1) i.succ r =
      (if i.succ=r then 1 else 0) - (if i.castSucc=r then 1 else 0) := by
    simp [diff,delta,Fin.ext_iff]
  simp [a,sub_mul,sum_sub_distrib]

theorem leave_first (A : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (j) :
    (diff (k+1)*A) 0 j=A 0 j := by
  rw [Matrix.mul_apply]
  have a (r : Fin (k+1)) : diff (k+1) 0 r = if 0=r then 1 else 0 := by
    by_cases h : 0=r
    · rw [← h];simp [diff,delta]
    have ne : 0≠r.val := fun a => h (Fin.ext a)
    simp [h,ne,diff,delta]
  simp [a]

variable {y : Fin (k+1) → ℕ} {t : Fin k → ℕ}

theorem compact_det (hy : StrictMono y) (ht : ∀ i, 0<t i) :
    (compact y t).det=(gapMatrix y t).det := by
  have eq : diff (k+1)*compact y t = gapMatrix y t := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      rw [leave_first]
      cases j using Fin.cases with
      | zero => simp [compact,key,ramp,gapMatrix,lengthAt,prev]
      | succ j => simp [compact,key,ramp,gapMatrix,interval,prev,(ht j).ne']
    | succ i =>
      rw [subtract_rows]
      have g := hy (Fin.castSucc_lt_succ (i:=i))
      cases j using Fin.cases with
      | zero => simp [compact,key,ramp,gapMatrix,lengthAt,prev,Nat.cast_sub g.le]
      | succ j =>
        simp only [compact,Matrix.of_apply,key,Fin.cons_succ,ramp,ite_eq_right (ht j).ne',
          gapMatrix,interval,prev,mem_Ico]
        split_ifs <;> omega
  rw [← eq,Matrix.det_mul,diff_det,one_mul]

theorem separated (hy : StrictMono y) {i j : Fin (k+1)} (lt : i<j) :
    y i ≤ prev y j := by
  cases j using Fin.cases with
  | zero => exact (not_lt_of_ge (Fin.zero_le i) lt).elim
  | succ j =>
    simp only [prev,Fin.cons_succ]
    exact hy.monotone (by simpa [Fin.le_def,Fin.lt_def] using lt)

theorem located (hy : StrictMono y) {i j : Fin (k+1)} {a b : ℕ}
    (ha : a ∈ interval y i) (hb : b ∈ interval y j) (h : a≤b) : i≤j := by
  by_contra! lt
  have := separated hy lt
  rw [interval,mem_Ico] at ha hb
  omega

theorem unique_location (hy : StrictMono y) {i j : Fin (k+1)} {a : ℕ}
    (ha : a ∈ interval y i) (hb : a ∈ interval y j) : i=j :=
  le_antisymm (located hy ha hb le_rfl) (located hy hb ha le_rfl)

end WordBases.Pieces.WindowPoly.Path
