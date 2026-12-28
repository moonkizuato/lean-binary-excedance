module
public import WordBases.ShiftPad

/-! Eliminate all chosen light nodes in the extended window. Row order
in the remaining square is arbitrary up to sign. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {e : Fin q → ℕ} {t : Fin (k+m) → ℕ} {y : Fin (k+1) → ℕ}

abbrev Layout (k m : ℕ) := Fin (k+m+1) ≃ Fin (k+1) ⊕ Fin m

theorem size (q k m : ℕ) : q+(k+1)+m=q+(k+m+1) := by omega

def arrange (q : ℕ) (u : Layout k m) : Fin q ⊕ Fin (k+m+1) ≃ Fin (q+(k+m+1)) :=
  ((Equiv.sumCongr (Equiv.refl _) u).trans (Equiv.sumAssoc _ _ _).symm).trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans (rowEquiv (size q k m)))

def lower (n : ℕ) (y : Fin (k+1) → ℕ) (i : Fin (k+1) ⊕ Fin m) (j : ℕ) : ℤ :=
  Sum.elim (fun r => ramp (y r) j) (fun l : Fin m => entry (n+l.val) j) i

def remaining (q : ℕ) (u : Layout k m) (y : Fin (k+1) → ℕ) (t : Fin (k+m) → ℕ) :
    Matrix (Fin (k+m+1)) (Fin (k+m+1)) ℤ :=
  Matrix.of fun i j => lower (q+(k+1)) y (u i) (key t j)

def product (m : ℕ) (e : Fin q → ℕ) (y : Fin (k+1) → ℕ) :=
  pad (size q k m) (labels e y) * axes (q+(k+m+1))

theorem front (u : Layout k m) (lo : Bounded (q+(k+m)) e) (i : Fin q) (j) :
    product m e y (arrange q u (.inl i)) j=if e i=j.val then 1 else 0 := by
  change (pad (size q k m) (labels e y) * axes (q+(k+m+1)))
    (rowEquiv (size q k m) (.inl (i.castAdd (k+1)))) j = _
  rw [pad_low_axes]
  simp only [labels,Fin.append_left]
  exact step_axes (lo i) j

theorem back (u : Layout k m) (hi : Bounded (q+(k+m)+1) y) (i : Fin (k+m+1)) (j) :
    product m e y (arrange q u (.inr i)) j=lower (q+(k+1)) y (u i) j.val := by
  simp only [arrange,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr]
  cases u i with
  | inl r =>
    change (pad (size q k m) (labels e y) * axes (q+(k+m+1)))
      (rowEquiv (size q k m) (.inl (Fin.natAdd q r))) j=ramp (y r) j.val
    rw [pad_low_axes]
    simp only [labels,Fin.append_right]
    exact point_axes (hi r) j
  | inr r => exact pad_high_axes _ _ r j

theorem compact_window (u : Layout k m) (h : Split e t) (hi : Bounded (q+(k+m)+1) y) :
    (Tiles.diagonal m (liftWords m e y)).det.natAbs=(remaining q u y t).det.natAbs := by
  let A := product m e y
  let C : Matrix (Fin (k+m+1)) (Fin q) ℤ := Matrix.of fun i j => lower (q+(k+1)) y (u i) (e j)
  have eq : A.submatrix (arrange q u) (columns h) = Matrix.fromBlocks 1 0 C (remaining q u y t) := by
    ext i j
    unfold A
    cases i <;> cases j
    · rename_i i j
      rw [submatrix_apply,front u h.edge,fromBlocks_apply₁₁,Matrix.one_apply]
      change (if e i=e j then _ else _) = _
      simp only [h.einj.eq_iff]
    · rename_i i j
      rw [submatrix_apply,front u h.edge,fromBlocks_apply₁₂,Matrix.zero_apply]
      exact ite_eq_right (h.no_key i j)
    · rw [submatrix_apply,back u hi];rfl
    rw [submatrix_apply,back u hi];rfl
  have p := Matrix.abs_det_submatrix_equiv_equiv (arrange q u) (columns h) A
  rw [eq,det_fromBlocks_zero₁₂,det_one,one_mul] at p
  unfold A product at p
  rw [det_mul,axes_det,mul_one,pad_det] at p
  rw [label_det h.edge hi]
  exact Nat.cast_injective (R:=ℤ) (by rw [Int.natCast_natAbs,Int.natCast_natAbs,p])

end WordBases.Pieces.WindowPoly.Path.Shift
