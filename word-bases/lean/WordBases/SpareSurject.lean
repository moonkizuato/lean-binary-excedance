module
public import WordBases.SpareCorner

/-! A right inverse gives an explicit completing row of cofactors. Taking a
trace leaves one because the matrix has one more column than rows. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

variable {P : Matrix (Fin n) (Fin (n+1)) ℤ} {Q : Matrix (Fin (n+1)) (Fin n) ℤ}

theorem prepend_det (P : Matrix (Fin n) (Fin (n+1)) ℤ) (x : Fin (n+1) → ℤ) :
    (prepend x P).det=∑ i, (prepend (axis i) P).det*x i := by
  have sub (v : Fin (n+1) → ℤ) (j : Fin (n+1)) :
      (prepend v P).submatrix Fin.succ j.succAbove=P.submatrix id j.succAbove := by
    ext i l
    simp only [submatrix_apply,prepend_succ,id_eq]
  have e (i : Fin (n+1)) :
      (prepend (axis i) P).det=(-1:ℤ)^i.val*(P.submatrix id i.succAbove).det := by
    rw [det_succ_row_zero]
    simp [prepend_zero,sub,axis,mul_ite,ite_mul]
  rw [det_succ_row_zero]
  apply sum_congr rfl
  intro i _
  rw [prepend_zero,sub,e]
  ring

def closing (Q : Matrix (Fin (n+1)) (Fin n) ℤ) (i : Fin (n+1)) :=
  (prepend (axis i) Qᵀ).det

theorem closing_det (h : P*Q=1) : (prepend (closing Q) P).det=1 := by
  have e (j : Fin n) : ∑ i, Q i j*P j i=1 := by
    have a := congrArg (fun D : Matrix (Fin n) (Fin n) ℤ => D j j) h
    simpa [Matrix.mul_apply,Matrix.one_apply,mul_comm] using a
  rw [prepend_det]
  simp only [closing,diag_cofactor h,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun i j => Q i j*P j i)]
  simp [e]

def pascal (y : Fin n → ℕ) : Matrix (Fin n) (Fin (n+1)) ℤ :=
  Matrix.of fun i j => ((y i).choose (j.val+1) : ℤ)

def evaluate (y : Fin n → ℕ) (c : Fin (n+1) → ℤ) (i : Fin n) : ℤ :=
  ∑ j, ((y i).choose (j.val+1):ℤ)*c j

theorem eval_iff (y : Fin n → ℕ) (pos : ∀ i, 0<y i) :
    Function.Surjective (evaluate y) ↔ Function.Injective y ∧ ∀ i, y i≤n+1 := by
  constructor
  · intro onto
    choose c hc using fun i : Fin n => onto (axis i)
    let Q : Matrix (Fin (n+1)) (Fin n) ℤ := Matrix.of fun j i => c i j
    have h : pascal y * Q=1 := by
      ext i j
      change evaluate y (c j) i=_
      rw [hc,axis,Matrix.one_apply]
      simp only [eq_comm (a:=j)]
    apply (completion_iff _ pos).mp
    refine ⟨prepend (closing Q) (pascal y),?_,by rw [closing_det h];rfl⟩
    intro i j
    rw [prepend_succ]
    rfl
  rintro ⟨inj,cap⟩ v
  obtain ⟨u,hy⟩ := Edge.find_omission inj (fun i => mem_Icc.mpr ⟨pos i,cap i⟩)
  let g : Fin (n+1) → ℕ := Fin.cons u y
  have fi : Function.Injective g := by
    refine Fin.cons_injective_iff.mpr ⟨?_,inj⟩
    rintro ⟨i,e⟩
    exact (mem_erase.mp (hy.rest i)).1 e
  have ok (i) : 0<g i ∧ g i≤n+1 := by
    cases i using Fin.cases with
    | zero => simp only [g,Fin.cons_zero];exact mem_Icc.mp hy.mem
    | succ i => simp only [g,Fin.cons_succ];exact ⟨pos i,cap i⟩
  have eq := inverse_node g ok fi
  have right (i j : Fin n) :
      ∑ r : Fin (n+1), ((y i).choose (r.val+1):ℤ)*pivotMap g r j.succ =
        if i=j then 1 else 0 := by
    have e := congrArg (fun B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ => B i.succ j.succ) eq
    simpa [Matrix.mul_apply,g,Matrix.one_apply] using e
  refine ⟨fun r => ∑ j : Fin n, pivotMap g r j.succ*v j,?_⟩
  funext i
  simp only [evaluate,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,right,ite_mul]

end WordBases.Pieces.WindowPoly.Spare
