module
public import WordBases.ShiftReflect

/-! A four-gap block of total score zero. Two adjacent binomial terms
balance by their ratio and the last two cuts are mirror images. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {p r u : ℕ}

def width (a p r : ℕ) := 2*a+2*p+2*r+1

def core (a p r u : ℕ) : Strip 4 :=
  ![⟨a,a+p,a+p+1⟩,
    ⟨a+p+1,a+p+1,a+2*p+1⟩,
    ⟨a+2*p+1,a+2*p+1+u,a+2*p+1+r⟩,
    ⟨a+2*p+1+r,a+2*r-u,a+2*p+1+2*r⟩]

theorem width_odd (a p r : ℕ) : Odd (width a p r) :=
  ⟨a+p+r,by unfold width;omega⟩

theorem balance {t N : ℕ} (b : p*(N-t)=(p+1)*(t+1)) :
    ((p+1:ℕ):ℤ)*alt N t + (p:ℤ)*alt N (t+1)=0 := by
  have e : p*N.choose (t+1)=(p+1)*N.choose t := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<t+1 by omega)
    rw [mul_assoc,Nat.choose_succ_right_eq]
    calc
      _ = N.choose t*(p*(N-t)) := by ring
      _ = _ := by rw [b];ring
  have f : (p:ℤ)*(N.choose (t+1):ℤ)=((p+1:ℕ):ℤ)*(N.choose t:ℤ) := by exact_mod_cast e
  unfold alt
  rw [pow_succ]
  calc
    _ = (-1:ℤ)^t * (((p+1:ℕ):ℤ)*(N.choose t:ℤ)-(p:ℤ)*(N.choose (t+1):ℤ)) := by ring
    _ = _ := by rw [f,sub_self,mul_zero]

theorem adjacent (h : a+p+1=2*p*r) :
    ((p+1:ℕ):ℤ)*alt (width a p r) (a+p) + (p:ℤ)*alt (width a p r) (a+p+1)=0 := by
  apply balance
  rw [show width a p r-(a+p)=a+p+1+2*r by unfold width;omega]
  calc
    _ = p*(a+p+1)+2*p*r := by ring
    _ = _ := by rw [← h];ring

theorem core_span (a) (hp : 0<p) (hu : u<r-2*p) :
    Span a (width a p r-a) (core a p r u) := by
  constructor
  · intro i
    fin_cases i <;> simp [core,width] <;> omega
  · intro i eq
    have : i=0 := Fin.ext eq
    rw [this];rfl
  · intro i eq
    have : i=3 := Fin.ext (by omega)
    rw [this];simp [core,width];omega
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | rfl | simp at eq

theorem core_zero (_hp : 0<p) (hu : u<r-2*p) (h : a+p+1=2*p*r) :
    tally (width a p r) (core a p r u)=0 := by
  have neg := reflected_alt (width_odd a p r) (a:=a+2*p+1+u) (by unfold width;omega)
  rw [show width a p r-(a+2*p+1+u)=a+2*r-u by unfold width;omega] at neg
  rw [tally,Fin.sum_univ_four]
  change ((a+p+1-a:ℕ):ℤ)*alt (width a p r) (a+p) +
    ((a+2*p+1-(a+p+1):ℕ):ℤ)*alt (width a p r) (a+p+1) +
    ((a+2*p+1+r-(a+2*p+1):ℕ):ℤ)*alt (width a p r) (a+2*p+1+u) +
    ((a+2*p+1+2*r-(a+2*p+1+r):ℕ):ℤ)*alt (width a p r) (a+2*r-u) = 0
  rw [show a+p+1-a=p+1 by omega,show a+2*p+1-(a+p+1)=p by omega,
    show a+2*p+1+r-(a+2*p+1)=r by omega,show a+2*p+1+2*r-(a+2*p+1+r)=r by omega,
    adjacent h,neg]
  ring

end WordBases.Pieces.WindowPoly.Path.Shift
