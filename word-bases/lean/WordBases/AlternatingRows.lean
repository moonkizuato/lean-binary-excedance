module
public import WordBases.ThreeRows

/-! A discrete inverse for the nonconstant columns of the Pascal triangle.
All row labels in this file are positive node values, one more than the
zero-height labels of the corresponding heavy words. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Matrix Finset
variable {n : ℕ}

private theorem alternating_pair {x t : ℕ} (p : 0<t) (hx : x≤n) :
    (∑ j : Fin n, (x.choose (j.val+1):ℤ) *
      ((-1:ℤ)^(j.val+1)*(↑((j.val+1).choose t)))) =
      if x=t then (-1:ℤ)^t else 0 := by
  let f (j : ℕ) := (x.choose j:ℤ) * ((-1:ℤ)^j * (j.choose t:ℤ))
  have e : (∑ j : Fin n, f (j.val+1)) = ∑ j ∈ range (n+1), f j := by
    rw [sum_range_succ',Fin.sum_univ_eq_sum_range (fun j => f (j+1))]
    simp [f,Nat.choose_eq_zero_of_lt p]
  change (∑ j : Fin n, f (j.val+1))=_
  rw [e]
  have tail : (∑ j ∈ range (n+1), f j) = ∑ j ∈ range (x+1), f j := by
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have g : x<j := by rw [mem_range] at hj;omega
    simp [f,Nat.choose_eq_zero_of_lt g]
  rw [tail]
  by_cases h : x<t
  · rw [ite_eq_right h.ne]
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    simp [f,Nat.choose_eq_zero_of_lt (show j<t by omega)]
  rw [show x+1=t+(x-t+1) by omega,sum_range_add]
  have z : (∑ j ∈ range t, f j)=0 := by
    apply sum_eq_zero
    intro j hj
    simp [f,Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
  have part (j : ℕ) :
      f (t+j)=((-1:ℤ)^t*(x.choose t:ℤ))*((-1:ℤ)^j*((x-t).choose j:ℤ)) := by
    have g := Nat.choose_mul (n:=x) (show t ≤ t+j by omega)
    rw [Nat.add_sub_cancel_left] at g
    unfold f
    rw [pow_add]
    calc
      _ = ((-1:ℤ)^t*(-1:ℤ)^j)*(↑(x.choose (t+j)*(t+j).choose t):ℤ) := by
        push_cast;ring
      _ = _ := by rw [g];push_cast;ring
  simp only [z,zero_add,part,← mul_sum,Int.alternating_sum_range_choose]
  by_cases eq : x=t
  · simp [eq]
  simp [eq,show x-t≠0 by omega]

def signedNode (t j : ℕ) : ℤ := (-1:ℤ)^j*(j.choose t:ℤ)

def response (v : Fin n → ℤ) (t : ℕ) : ℤ :=
  ∑ j, v j*signedNode t (j.val+1)

def pivotMap (g : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j i => signedNode (g i) (j.val+1)*(-1:ℤ)^(g i)

theorem inverse_node (g : Fin n → ℕ) (ok : ∀ i, 0<g i ∧ g i≤n)
    (inj : Function.Injective g) :
    (Matrix.of fun i j => ((g i).choose (j.val+1):ℤ)) * pivotMap g = 1 := by
  ext i t
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.of_apply,pivotMap,← mul_assoc,← sum_mul]
  unfold signedNode
  rw [alternating_pair (ok t).1 (ok i).2]
  by_cases e : i=t
  · rw [ite_eq_left (congrArg g e),ite_eq_left e,← mul_pow]
    simp
  simp [e,inj.eq_iff]

theorem pivot_unit (g : Fin n → ℕ) (ok : ∀ i, 0<g i ∧ g i≤n)
    (inj : Function.Injective g) :
    (pivotMap g).det.natAbs=1 := by
  have e := congrArg Matrix.det (inverse_node g ok inj)
  rw [Matrix.det_mul,Matrix.det_one,Int.mul_eq_one_iff_eq_one_or_neg_one] at e
  rcases e with h|h <;> rw [h.2] <;> decide

theorem pivot_entry (A : Matrix (Fin n) (Fin n) ℤ) (g : Fin n → ℕ) (i j : Fin n) :
    (A*pivotMap g) i j = response (A i) (g j) * (-1:ℤ)^(g j) := by
  simp [Matrix.mul_apply,pivotMap,response,sum_mul,mul_assoc]

end WordBases.Pieces.WindowPoly
