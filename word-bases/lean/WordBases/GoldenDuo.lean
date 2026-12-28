module
public import WordBases.GoldenMirror

/-! A pair of adjacent cuts contributes zero when the total length divides N+1 and the ending position is a compatible multiple. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Golden
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {N A E U R D X Y Z P : ℕ}

def duo (E R P : ℕ) : Strip 2 :=
  ![⟨E-R,E-P-1,E-P⟩,⟨E-P,E-P,E⟩]

theorem pair_span (low : 0<P) (hi : P<R) (fit : R≤E) :
    Span (E-R) E (duo E R P) := by
  constructor
  · intro i
    fin_cases i <;> simp [duo] <;> omega
  · intro i eq
    rw [show i=0 by apply Fin.ext;exact eq]
    rfl
  · intro i eq
    rw [show i=1 by apply Fin.ext;change i.val=1;omega]
    rfl
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | rfl | simp at eq

theorem adjacent_zero (l : 0<P) (r : P<R) (dim : N+1=R*D)
    (position : E=P*(D+1)) (fit : R≤E) :
    tally N (duo E R P)=0 := by
  have eq : E-P=P*D := by rw [position,mul_add,mul_one];omega
  have pt : E-P≤N+1 := eq.le.trans ((Nat.mul_le_mul_right _ r.le).trans dim.ge)
  have rat : P*(N-(E-P-1))=(R-P)*(E-P) := by
    rw [show N-(E-P-1)=N+1-(E-P) by omega,eq,dim,← Nat.sub_mul]
    ring
  have z : P*N.choose (E-P)=(R-P)*N.choose (E-P-1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<E-P by omega)
    have h := Nat.choose_succ_right_eq N (E-P-1)
    rw [show E-P-1+1=E-P by omega] at h
    rw [mul_assoc,h,mul_left_comm,rat]
    ring
  have y : (P:ℤ)*(N.choose (E-P):ℤ)=((R-P:ℕ):ℤ)*(N.choose (E-P-1):ℤ) := by
    exact_mod_cast z
  rw [tally,Fin.sum_univ_two]
  change ((E-P-(E-R):ℕ):ℤ)*alt N (E-P-1)+((E-(E-P):ℕ):ℤ)*alt N (E-P)=0
  rw [show E-P-(E-R)=R-P by omega,show E-(E-P)=P by omega,alt,alt]
  have neg : (-1:ℤ)^(E-P)=(-1:ℤ)^(E-P-1)*(-1) := by
    rw [← pow_succ,show E-P-1+1=E-P by omega]
  rw [neg]
  calc
    _ = (-1:ℤ)^(E-P-1)*(((R-P:ℕ):ℤ)*(N.choose (E-P-1):ℤ)-
          (P:ℤ)*(N.choose (E-P):ℤ)) := by ring
    _ = _ := by rw [y,sub_self,mul_zero]

end WordBases.Pieces.WindowPoly.Path.Shift.Golden
