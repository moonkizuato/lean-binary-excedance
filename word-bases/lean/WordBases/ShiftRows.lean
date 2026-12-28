module
public import WordBases.ShiftAxes

/-! The leading block in the enlarged Pascal matrix is the reversed
original word window, for any offset. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {e : Fin q → ℕ} {y : Fin (k+1) → ℕ}

def liftWords (m : ℕ) (e : Fin q → ℕ) (y : Fin (k+1) → ℕ) : Fin (q+(k+1)) → ℕ :=
  Fin.append (nodeWord (m+(q+k-1)) ∘ e) (nodeWord (m+(q+k)) ∘ y)

def labels (e : Fin q → ℕ) (y : Fin (k+1) → ℕ) (i : Fin (q+(k+1))) (a : ℕ) : ℤ :=
  Fin.append (fun l => step (e l) a) (fun r => ((y r).choose (a+1):ℤ)) i

theorem light_cap (lo : Bounded (q+(k+m)) e) (i : Fin q) :
    e i ∈ Icc 1 (m+(q+k-1)+1) := by
  have h := mem_Icc.mp (lo i)
  exact mem_Icc.mpr (by omega)

theorem lift_weight (lo : Bounded (q+(k+m)) e) (hi : Bounded (q+(k+m)+1) y) (i) :
    wt (liftWords m e y i)=m+profile q k i := by
  cases i using Fin.addCases with
  | left i =>
    rw [liftWords,Fin.append_left,profile,Fin.append_left,Function.comp_apply]
    exact Edge.weight (light_cap lo i)
  | right i =>
    rw [liftWords,Fin.append_right,profile,Fin.append_right,Function.comp_apply]
    exact Edge.weight (by rw [show m+(q+k)+1=q+(k+m)+1 by omega];exact hi i)

theorem lift_small (m) (e : Fin q → ℕ) (y : Fin (k+1) → ℕ) (i) :
    liftWords m e y i < 2^(wt (liftWords m e y i)+1) := by
  cases i using Fin.addCases
  · rw [liftWords,Fin.append_left];exact letter_small _ _
  rw [liftWords,Fin.append_right];exact letter_small _ _

theorem shifted_code {W : Fin n → ℕ} {h : ℕ} (i) (p : w ∈ Icc 1 (m+h+1))
    (a : W i=nodeWord (m+h) w) (j : Fin n) :
    backwards m W i j=nodeRow (h,w) j.rev := by
  obtain ⟨u,v⟩ := mem_Icc.mp p
  simp only [backwards,ordinary,submatrix_apply,of_apply,id_eq,Fin.revPerm_apply,a,nodeWord]
  have r := node_row m h (w-1) (by omega) j.rev
  simpa only [show w-1+1=w by omega] using r

theorem label_row (lo : Bounded (q+(k+m)) e) (hi : Bounded (q+(k+m)+1) y) (i j) :
    backwards m (liftWords m e y) i j=labels e y i j.val := by
  cases i using Fin.addCases with
  | left i =>
    rw [shifted_code (h:=q+k-1) _ (light_cap lo i) (by rw [liftWords,Fin.append_left];rfl),
      labels,Fin.append_left]
    have pi : 0<q := Nat.zero_lt_of_lt i.isLt
    have b := congrFun (Edge.light_row (show q+k-1+1=q+k by omega) (e i)) j
    rw [b]
    cases j using Fin.cases <;> simp [step,Edge.shifted]
  | right i =>
    have ok : y i ∈ Icc 1 (m+(q+k)+1) := by
      rw [show m+(q+k)+1=q+(k+m)+1 by omega];exact hi i
    rw [shifted_code (h:=q+k) _ ok (by rw [liftWords,Fin.append_right];rfl),labels,Fin.append_right]
    simp only [nodeRow,Fin.val_rev]
    rw [ite_eq_left (by omega),show q+k+1-(q+(k+1)-(j.val+1))=j.val+1 by omega]

theorem label_det (lo : Bounded (q+(k+m)) e) (hi : Bounded (q+(k+m)+1) y) :
    (Tiles.diagonal m (liftWords m e y)).det.natAbs =
    (Matrix.of fun i (j : Fin (q+(k+1))) => labels e y i j.val).det.natAbs := by
  have top (i) : wt (liftWords m e y i)<m+(q+(k+1)) := by
    rw [lift_weight lo hi]
    cases i using Fin.addCases <;> simp only [profile,Fin.append_left,Fin.append_right] <;> omega
  have r : backwards m (liftWords m e y) =
      Matrix.of fun i (j : Fin (q+(k+1))) => labels e y i j.val := by
    ext i j
    exact label_row lo hi i j
  rw [← r]
  have sq : (backwards m (liftWords m e y)).det^2=(Tiles.diagonal m (liftWords m e y)).det^2 := by
    rw [backwards,Matrix.det_permute',mul_pow,same_det _ _ top]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n:=q+(k+1)))) with z|z <;>
      rw [z] <;> simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with b|b <;> simp [b]

end WordBases.Pieces.WindowPoly.Path.Shift
