module
public import WordBases.ShiftDoubleRows

/-! The only remaining column is the truncated binomial expansion of a
step function. Inside the initial interval its value is exactly zero or one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Double
open SequenceProofs Finset Matrix
variable {n q m u y a b : ℕ}


def value (n u y : ℕ) : ℤ :=
  ∑ i ∈ range n, (y.choose (i+1):ℤ)*coeff i u

theorem value_at (h : u ∈ Icc 1 (n+1)) (p : y ∈ Icc 1 (n+2)) :
    value (n+2) u y=if u<y then 1 else 0 := by
  have b := mem_Icc.mp h
  let j : Fin (n+2) := ⟨u,by omega⟩
  have g := point_axes p j
  rw [value,← Fin.sum_univ_eq_sum_range]
  simpa only [axes,of_apply,j,entry,ramp,ite_eq_right (show u≠0 by omega)] using g

theorem response_value (p : 0<u) (q y : ℕ) :
    response (high q y) u * (-1:ℤ)^u = value (q+2) u y := by
  rw [value,sum_range_succ',response,sum_mul]
  simp only [high]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (y.choose (i+2):ℤ)*signedNode u (i+1)*(-1:ℤ)^u)]
  simp [signedNode,coeff,Nat.choose_eq_zero_of_lt p,mul_assoc]

def cross (n u a b : ℕ) : ℤ :=
  (a:ℤ)*value n u b-(b:ℤ)*value n u a

theorem response_join (p : 0<u) (q a b : ℕ) :
    response (join q a b) u * (-1:ℤ)^u = cross (q+2) u a b := by
  have e : response (join q a b) u =
      (a:ℤ)*response (high q b) u+ (-(b:ℤ))*response (high q a) u := by
    simp [response,join,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]
  rw [e,add_mul,mul_assoc,mul_assoc,response_value p,response_value p,cross]
  ring

theorem cross_det {e : Fin q → ℕ} (h : Edge.Omit e u) (a b) :
    (small e (join q a b)).det.natAbs=(cross (q+2) u a b).natAbs := by
  rw [h.absolute _ (small_rows _ _),← response_join (mem_Icc.mp h.mem).1]
  have e0 : small e (join q a b) 0=join q a b := by funext j;simp [small]
  rw [e0,Int.natAbs_mul]
  simp

end WordBases.Pieces.WindowPoly.Path.Shift.Double
