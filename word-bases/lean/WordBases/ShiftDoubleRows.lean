module
public import WordBases.ShiftDouble

/-! Put the heavy words first, then use integral completion rigidity
on the remaining consecutive Pascal columns. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Double
open SequenceProofs Finset Matrix
variable {n q m u y a b : ℕ}


def order (q : ℕ) : Fin (q+2) → Fin (q+2) :=
  Fin.cons (Fin.natAdd q 0) (Fin.cons (Fin.natAdd q 1) (Fin.castAdd 2))

theorem order_inj (q : ℕ) : Function.Injective (order q) := by
  rw [order,Fin.cons_injective_iff,Fin.cons_injective_iff]
  refine ⟨?_,?_,Fin.castAdd_injective _ _⟩
  · rintro ⟨i,g⟩
    cases i using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ,Fin.ext_iff,Fin.val_natAdd,Fin.val_one,
        Fin.val_zero,Fin.val_castAdd] at g <;> omega
  rintro ⟨i,g⟩
  simp only [Fin.ext_iff,Fin.val_natAdd,Fin.val_one,Fin.val_castAdd] at g
  omega

variable {e : Fin q → ℕ} {v : Fin 2 → ℕ}

theorem label_order (e : Fin q → ℕ) (v : Fin 2 → ℕ) :
    (Matrix.of fun i (j : Fin (q+2)) => labels e v i j.val).submatrix (order q) id =
      big e (v 0) (v 1) := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases <;> simp [order,labels,big,high]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases <;> simp [order,labels,big,high]
    | succ i =>
      cases j using Fin.cases <;> simp [order,labels,big,step]

theorem reduce (lo : Bounded (q+(1+m)) e) (hi : Bounded (q+(1+m)+1) v) :
    (Tiles.diagonal m (liftWords m e v)).det.natAbs=(small e (join q (v 0) (v 1))).det.natAbs := by
  let σ := Equiv.ofBijective (order q) ⟨order_inj _,Finite.surjective_of_injective (order_inj _)⟩
  have eq := Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl _)
    (Matrix.of fun i (j : Fin (q+2)) => labels e v i j.val)
  change |((Matrix.of fun i (j : Fin (q+2)) => labels e v i j.val).submatrix (order q) id).det|=_ at eq
  rw [label_order,expand] at eq
  rw [label_det lo hi]
  exact Nat.cast_injective (R:=ℤ) (by rw [Int.natCast_natAbs,Int.natCast_natAbs,eq])

theorem omission (lo : Bounded (q+(1+m)) e) (hi : Bounded (q+(1+m)+1) v)
    (d : (Tiles.diagonal m (liftWords m e v)).det.natAbs=1) :
    ∃ u, Edge.Omit e u := by
  rw [reduce lo hi] at d
  have rows := small_rows e (join q (v 0) (v 1))
  have pos (i) : 0<e i := (mem_Icc.mp (lo i)).1
  exact Edge.find_omission (rows.injective d)
    (fun i => mem_Icc.mpr ⟨pos i,rows.rigidity d pos i⟩)

end WordBases.Pieces.WindowPoly.Path.Shift.Double
