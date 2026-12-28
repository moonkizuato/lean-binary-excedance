module
public import WordBases.PathCoordinates

/-! Split selected edges from unused cuts. Only heavy rows and cut columns
remain after the coordinate pivots are removed. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

structure Split (e : Fin q → ℕ) (t : Fin k → ℕ) : Prop where
  edge : ∀ i, e i ∈ Icc 1 (q+k)
  cut : ∀ j, t j ∈ Icc 1 (q+k)
  einj : Function.Injective e
  tinj : Function.Injective t
  away : ∀ i j, e i ≠ t j

variable {e : Fin q → ℕ} {t : Fin k → ℕ}

def key (t : Fin k → ℕ) : Fin (k+1) → ℕ := Fin.cons 0 t

def index (e : Fin q → ℕ) (t : Fin k → ℕ) : Fin q ⊕ Fin (k+1) → ℕ :=
  Sum.elim e (key t)

theorem Split.key_inj (s : Split e t) : Function.Injective (key t) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,s.tinj⟩
  rintro ⟨j,z⟩
  have := mem_Icc.mp (s.cut j)
  omega

theorem Split.no_key (s : Split e t) (i j) : e i ≠ key t j := by
  cases j using Fin.cases with
  | zero => simp only [key,Fin.cons_zero];have := mem_Icc.mp (s.edge i);omega
  | succ j => simpa [key] using s.away i j

theorem Split.index_inj (s : Split e t) : Function.Injective (index e t) := by
  intro a b
  cases a <;> cases b
  · simpa [index] using @s.einj _ _
  · intro h;exact (s.no_key _ _ h).elim
  · intro h;exact (s.no_key _ _ h.symm).elim
  intro h;exact congrArg Sum.inr (s.key_inj h)

theorem Split.index_bounded (s : Split e t) (x) : index e t x < q+(k+1) := by
  cases x with
  | inl i => change e i < q+(k+1);have := mem_Icc.mp (s.edge i);omega
  | inr j =>
    cases j using Fin.cases with
    | zero => simp [index,key]
    | succ j => simp only [index,Sum.elim_inr,key,Fin.cons_succ];have := mem_Icc.mp (s.cut j);omega

noncomputable def columns (s : Split e t) : Fin q ⊕ Fin (k+1) ≃ Fin (q+(k+1)) :=
  Equiv.ofBijective (fun x => ⟨index e t x,s.index_bounded x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => s.index_inj (congrArg Fin.val h),by simp⟩)

def compact (y : Fin (k+1) → ℕ) (t : Fin k → ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
  Matrix.of fun i j => ramp (y i) (key t j)

theorem Split.reduce (s : Split e t) (y : Fin (k+1) → ℕ)
    (A : Matrix (Fin (q+(k+1))) (Fin (q+(k+1))) ℤ)
    (front : ∀ i : Fin q, ∀ j, A (i.castAdd (k+1)) j = if e i=j.val then 1 else 0)
    (back : ∀ i : Fin (k+1), ∀ j, A (Fin.natAdd q i) j = ramp (y i) j.val) :
    A.det.natAbs = (compact y t).det.natAbs := by
  let C : Matrix (Fin (k+1)) (Fin q) ℤ := Matrix.of fun i j => ramp (y i) (e j)
  have eq : A.submatrix finSumFinEquiv (columns s) =
      Matrix.fromBlocks 1 0 C (compact y t) := by
    ext i j
    cases i <;> cases j
    · rename_i i j
      rw [submatrix_apply,finSumFinEquiv_apply_left,front,fromBlocks_apply₁₁,Matrix.one_apply]
      change (if e i=e j then _ else _) = _
      simp only [s.einj.eq_iff]
    · rename_i i j
      rw [submatrix_apply,finSumFinEquiv_apply_left,front,fromBlocks_apply₁₂,Matrix.zero_apply]
      exact ite_eq_right (s.no_key i j)
    · rw [submatrix_apply,finSumFinEquiv_apply_right,back]
      rfl
    rw [submatrix_apply,finSumFinEquiv_apply_right,back]
    rfl
  have p := Matrix.abs_det_submatrix_equiv_equiv finSumFinEquiv (columns s) A
  rw [eq,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul] at p
  exact Nat.cast_injective (R:=ℤ) (by rw [Int.natCast_natAbs,Int.natCast_natAbs,p])

end WordBases.Pieces.WindowPoly.Path
