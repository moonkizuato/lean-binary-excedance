module
public import WordBases.SpareDivide

/-! A positive Pascal array of width n+1 with n rows admits an integral
unimodular completion exactly when its labels are distinct in 1 through n+1. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

variable {y : Fin n → ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}

theorem Rows.rigidity (h : Rows A y) (unit : A.det.natAbs=1) (pos : ∀ i, 0<y i) :
    ∀ i, y i≤n+1 := by
  intro i
  obtain ⟨j,_,top⟩ := exists_max_image univ y ⟨i,mem_univ _⟩
  have cap (v) := top v (mem_univ v)
  by_contra! big
  have large : n+1<y j := big.trans_le (cap i)
  obtain ⟨s,eq⟩ := Nat.exists_eq_add_of_le large.le
  have span := h.span unit pos cap ⟨j,rfl⟩
  obtain ⟨t,g⟩ := span.holes eq
  have l := g.excess span large eq
  have right : Holes (n+1+s) y t := eq ▸ g
  have p : 0<scale (n+1+s) s :=
    prod_pos (fun v _ => Nat.choose_pos (by omega))
  have d := right.divides h (fun v => mem_Icc.mpr ⟨pos v,(cap v).trans_eq eq⟩) unit
  rw [eq] at l
  exact l.not_ge (Nat.le_of_dvd p d)

theorem completion_iff (y : Fin n → ℕ) (pos : ∀ i, 0<y i) :
    (∃ A, Rows A y ∧ A.det.natAbs=1) ↔
      Function.Injective y ∧ ∀ i, y i≤n+1 := by
  constructor
  · rintro ⟨A,h,u⟩
    exact ⟨h.injective u,h.rigidity u pos⟩
  rintro ⟨inj,cap⟩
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
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i j => ((g i).choose (j.val+1):ℤ)
  have e : A*pivotMap g=1 := inverse_node g ok fi
  refine ⟨A,fun i j => by simp [A,g],?_⟩
  have f := congrArg (fun B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ => B.det.natAbs) e
  simpa only [det_mul,det_one,Int.natAbs_mul,pivot_unit g ok fi,mul_one,Int.natAbs_one] using f

end WordBases.Pieces.WindowPoly.Spare
