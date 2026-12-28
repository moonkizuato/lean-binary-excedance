module
public import WordBases.SparePad

/-! The inverse Pascal transform sends every selected row to its own column.
The remaining rows have a binomial factor in each missing column. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

variable {y : Fin n → ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}

def scaled (s : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (y : Fin n → ℕ) :
    Matrix (Fin (n+1+s)) (Fin (n+1+s)) ℤ :=
  Matrix.of fun i j => fullScale (n+1) s i * (pad s A y * pivotMap (label (M:=n+1+s))) i j

theorem scaled_abs (unit : A.det.natAbs=1) (y : Fin n → ℕ) (s : ℕ) :
    (scaled s A y).det.natAbs=scale (n+1+s) s := by
  rw [scaled,det_mul_column,scale_prod,det_mul,pad_det,Int.natAbs_mul,Int.natAbs_mul,
    unit,pivot_unit label label_ok label_inj,Int.natAbs_natCast,mul_one,mul_one]

theorem Rows.scaled_row (h : Rows A y) (s : ℕ) (i : Fin n)
    (e : y i ∈ Icc 1 (n+1+s)) (j : Fin (n+1+s)) (off : y i≠label j) :
    scaled s A y (i.succ.castAdd s) j=0 := by
  obtain ⟨l,u⟩ := mem_Icc.mp e
  let r : Fin (n+1+s) := ⟨y i-1,by omega⟩
  have v : label r=y i := by dsimp [label,r];omega
  have ne : r≠j := by intro eq;rw [← v,eq] at off;contradiction
  have key := inverse_node (n:=n+1+s) label label_ok label_inj
  have z := congrArg (fun B : Matrix (Fin (n+1+s)) (Fin (n+1+s)) ℤ => B r j) key
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,ite_eq_right ne,v] at z
  rw [scaled,Matrix.of_apply,Matrix.mul_apply]
  simp only [h.pad_row]
  exact mul_eq_zero_of_right _ z

private theorem binomial_divides (M d t : ℕ) :
    M.choose t ∣ M.choose d*d.choose t := by
  by_cases l : t≤d
  · rw [Nat.choose_mul l];exact dvd_mul_right _ _
  rw [Nat.choose_eq_zero_of_lt (show d<t by omega),mul_zero]
  exact dvd_zero _

theorem scaled_tail (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (y : Fin n → ℕ)
    (i : Fin s) (j : Fin (n+1+s)) :
    ((n+1+s).choose (label j):ℤ) ∣ scaled s A y (Fin.natAdd (n+1) i) j := by
  have d : ((n+1+s).choose (label j):ℤ) ∣
      ((n+1+s).choose (n+1+i.val+1):ℤ)*(n+1+i.val+1).choose (label j) := by
    exact_mod_cast binomial_divides (n+1+s) (n+1+i.val+1) (label j)
  rw [scaled,Matrix.of_apply,fullScale,Fin.append_right,Matrix.mul_apply]
  simp only [pad_tail,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,pivotMap,
    Matrix.of_apply,signedNode,Fin.val_natAdd]
  apply (dvd_mul_of_dvd_left d ((-1:ℤ)^(n+1+i.val+1)*(-1:ℤ)^label j)).trans
  exact dvd_of_eq (by ring)

theorem Rows.factor (h : Rows A y) (s : ℕ) (hi : ∀ i, y i ∈ Icc 1 (n+1+s))
    (j : Fin (n+1+s)) (off : ∀ i, y i≠label j) (r : Fin (n+1+s))
    (ne : r≠(0 : Fin (n+1)).castAdd s) :
    ((n+1+s).choose (label j):ℤ) ∣ scaled s A y r j := by
  cases r using Fin.addCases with
  | left v =>
    cases v using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ i => rw [h.scaled_row _ i (hi i) j (off i)];exact dvd_zero _
  | right i => exact scaled_tail A y i j

end WordBases.Pieces.WindowPoly.Spare
