module
public import WordBases.ShiftExponential
public import WordBases.ShiftTripleWords

/-! A ratio b across two adjacent cuts and a redundant mirror of the second cut. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}

namespace RangeFamily
variable {N H x p k i j : ℕ}

theorem adjacent_zero (hx : 1≤x) (h : N+1=(b+1)*x) :
    (b:ℤ)*alt N (x-1) + alt N x = 0 := by
  have le : x≤N+1 := h.symm ▸ Nat.le_mul_of_pos_left x (Nat.succ_pos b)
  have e : N-(x-1)=b*x := by rw [add_mul,one_mul] at h;omega
  have a := Nat.choose_succ_right_eq N (x-1)
  rw [Nat.sub_add_cancel hx,e] at a
  have eq : N.choose x=b*N.choose (x-1) := by
    apply Nat.eq_of_mul_eq_mul_right hx
    rw [a];ring
  unfold alt
  have z : (-1:ℤ)^x= -((-1:ℤ)^(x-1)) := by
    calc
      _ = (-1:ℤ)^(x-1+1) := by rw [Nat.sub_add_cancel hx]
      _ = _ := by rw [pow_succ,mul_neg_one]
  rw [z,eq,Nat.cast_mul];ring

theorem twice (hx : 1≤x) (h : N+1=(b+1)*x) (p : ℕ) :
    ((b*p:ℕ):ℤ)*alt N (x-1) + (p:ℤ)*alt N x=0 := by
  rw [Nat.cast_mul]
  calc
    _ = (p:ℤ)*((b:ℤ)*alt N (x-1)+alt N x) := by ring
    _ = 0 := by rw [adjacent_zero hx h,mul_zero]

def three (N a x y : ℕ) : Strip 3 :=
  ![⟨a,x-1,x⟩,⟨x,x,y⟩,⟨y,N-x,N-a⟩]

theorem three_span (ax : a<x) (xy : x<u) (yu : u≤N-x) :
    Span a (N-a) (three N a x u) := by
  constructor
  · intro j
    fin_cases j <;> simp [three] <;> omega
  · intro j g
    have : j=0 := Fin.ext g
    rw [this];rfl
  · intro j g
    have : j=2 := Fin.ext (by omega)
    rw [this];rfl
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | simp at e

theorem three_score (odd : Odd N) (ax : a<x) (xy : x<u) (yu : u≤N-x)
    (h : N+1=(b+1)*x) (l : a+b*p=x) (e : u+u+a=N+x+p) :
    tally N (three N a x u)=0 := by
  rw [tally,Fin.sum_univ_three]
  change ((x-a:ℕ):ℤ)*alt N (x-1)+((u-x:ℕ):ℤ)*alt N x+
      ((N-a-u:ℕ):ℤ)*alt N (N-x)=0
  rw [reflected_alt odd (a:=x) (by omega),show x-a=b*p by omega,
    show u-x=N-a-u+p by omega,Nat.cast_add]
  calc
    _ = ((b*p:ℕ):ℤ)*alt N (x-1) + (p:ℤ)*alt N x := by ring
    _ = 0 := twice (show 1≤x by omega) h p

end RangeFamily

end WordBases.Pieces.WindowPoly.Path.Shift
