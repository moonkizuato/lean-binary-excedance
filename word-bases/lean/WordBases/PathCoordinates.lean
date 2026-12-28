module
public import WordBases.EdgeCount

/-! Adjacent weights at zero offset. In the coordinates z_1 and
z_{i+1}-z_i-z_1 the lighter rows become coordinate rows. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

def ramp (x j : ℕ) : ℤ := if j=0 then x else if j<x then 1 else 0

def cumulative (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ramp (i.val+1) j.val

theorem cumulative_det (n : ℕ) : (cumulative n).det=1 := by
  rw [cumulative,lower_det (fun i j => ramp (i+1) j)]
  · exact prod_eq_one (by intro i _;cases i <;> simp [ramp])
  intro i j h
  simp [ramp,show j≠0 by omega,show ¬ j < i+1 by omega]

def setup (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  pivotMap (fun i => i.val+1) * cumulative n

theorem setup_unit (n : ℕ) : (setup n).det.natAbs = 1 := by
  rw [setup,det_mul,cumulative_det,mul_one]
  exact pivot_unit _ (fun i => ⟨Nat.succ_pos _,i.isLt⟩)
    (fun i j e => Fin.ext (Nat.add_right_cancel e))

theorem transform (p : w ∈ Icc 1 n) (j : Fin n) :
    (∑ i : Fin n, ((w.choose (i.val+1)):ℤ)*setup n i j)=ramp w j.val := by
  let g (i : Fin n) := i.val+1
  have h := inverse_node g (fun i => ⟨Nat.succ_pos _,i.isLt⟩)
    (fun i j e => Fin.ext (Nat.add_right_cancel e))
  have e : (Matrix.of fun i l : Fin n => ((g i).choose (l.val+1):ℤ))*setup n =
      cumulative n := by
    rw [setup,← Matrix.mul_assoc]
    change (Matrix.of fun i l : Fin n => ((g i).choose (l.val+1):ℤ))*pivotMap g *
      cumulative n = _
    rw [h,Matrix.one_mul]
  have a := mem_Icc.mp p
  let u : Fin n := ⟨w-1,by omega⟩
  have b : u.val+1=w := by unfold u;simp only;omega
  have z := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A u j) e
  simpa only [Matrix.mul_apply,Matrix.of_apply,g,cumulative,b] using z

theorem heavy_row {W : Fin (n+1) → ℕ} (i) (p : w ∈ Icc 1 (n+1))
    (e : W i=nodeWord n w) (j : Fin (n+1)) :
    (backwards 0 W * setup (n+1)) i j = ramp w j.val := by
  rw [Matrix.mul_apply]
  simp only [Edge.code_top i p e]
  exact transform p j

theorem light_terms (p : w ∈ Icc 1 n) (j : Fin (n+1)) :
    nodeRow (n-1,w) j.rev = ((w+1).choose (j.val+1):ℤ) -
      (w.choose (j.val+1):ℤ) - (1:ℕ).choose (j.val+1) := by
  have a := mem_Icc.mp p
  have e := congrFun (Edge.light_row (show n-1+1=n by omega) w) j
  rw [Edge.shifted_step (d:=0),Edge.shifted_step (d:=0)] at e
  simpa only [Pi.sub_apply,Edge.shifted,
    Nat.zero_le,ite_true,Nat.sub_zero,Nat.choose_zero_succ,Nat.cast_zero,sub_zero] using e

theorem light_row {W : Fin (n+1) → ℕ} (i) (p : w ∈ Icc 1 n)
    (e : W i=nodeWord (n-1) w) (j : Fin (n+1)) :
    (backwards 0 W * setup (n+1)) i j = if w=j.val then 1 else 0 := by
  have a := mem_Icc.mp p
  have b : w ∈ Icc 1 (n-1+1) := by rwa [show n-1+1=n by omega]
  rw [Matrix.mul_apply]
  simp only [Edge.code_row i b e,light_terms p,sub_mul,sum_sub_distrib]
  rw [transform (w:=w+1) (mem_Icc.mpr ⟨by omega,by omega⟩),
      transform (w:=w) (mem_Icc.mpr ⟨by omega,by omega⟩),
      transform (w:=1) (mem_Icc.mpr ⟨by omega,by omega⟩)]
  unfold ramp
  split_ifs <;> omega

end WordBases.Pieces.WindowPoly.Path
