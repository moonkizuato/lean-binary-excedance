module
public import WordBases.QuadraticGap

/-! Scale the ordinary columns by 1, 2 and 6 so the rows with two
zeros can be treated as integer polynomials. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace Second
variable {u v w : Row} {k l d : ℤ}

def P : Row := (1,0,0)
def A : Row := (2,1,0)
def B : Row := (3,3,1)
def C : Row := (6,15,20)

def Unit3 (u v w : Row) : Prop := det u v w=1 ∨ det u v w= -1

theorem Unit3.rot (e : Unit3 u v w) : Unit3 v w u := by
  rwa [Unit3,show det v w u=det u v w by unfold det; ring]

theorem Unit3.swap (e : Unit3 u v w) : Unit3 v u w := by
  have t : det v u w= -det u v w := by unfold det; ring
  unfold Unit3 at *
  omega

theorem Unit3.primitive (e : Unit3 u v w) : PrimitiveRow u := by
  rcases e with e|e
  · exact ⟨cross v w,e⟩
  exact ⟨cross w v,by change det u w v=1; unfold det at *; linarith⟩

def stretch (u : Row) : Row := (u.1,2*u.2.1,6*u.2.2)

theorem scaled (u v w : Row) : det (stretch u) (stretch v) (stretch w)=12*det u v w := by
  unfold det stretch
  simp only
  ring

theorem Unit3.scaled_ne (e : Unit3 u v w) :
    det (stretch u) (stretch v) (stretch w)=12 ∨ det (stretch u) (stretch v) (stretch w)= -12 := by
  rw [scaled]
  unfold Unit3 at e
  omega

def X (k : ℤ) : Row := (2*(k+1),2*k*(k+2),k*(k-1)*(2*k+5))
def Y (k : ℤ) : Row := (3*(k+1),3*k*(k+3),3*(k-1)*(k^2+4*k+2))
def W (k : ℤ) : Row := (6*(k+1),6*k*(k+6),3*(k-1)*(2*k^2+17*k+40))

private theorem third (k : ℕ) :
    6*tetra (k+1)=(k+1:ℤ)*k*(k-1:ℤ) := by
  linarith only [common k,congrArg (fun t : ℤ => ((k:ℤ)+1)*t) (twice k)]

theorem sx (k : ℕ) : stretch (gap k A)=X k := by
  have t := twice (k+1)
  push_cast at t
  simp only [stretch,gap,X,A,Prod.mk.injEq]
  refine ⟨by ring,by linarith only [t],by linarith only [third k,twice k]⟩

theorem sy (k : ℕ) : stretch (gap k B)=Y k := by
  have t := twice (k+1)
  push_cast at t
  simp only [stretch,gap,Y,B,Prod.mk.injEq]
  refine ⟨by ring,by linarith only [t],by linarith only [third k,twice k]⟩

theorem sw (k : ℕ) : stretch (gap k C)=W k := by
  have t := twice (k+1)
  push_cast at t
  simp only [stretch,gap,W,C,Prod.mk.injEq]
  refine ⟨by ring,by linarith only [t],by linarith only [third k,twice k]⟩

theorem xxy_formula (d k v : ℤ) :
    det (X k) (X (k+d)) (Y (k+v))=3*d*test d k v := by
  simp only [det,X,Y,test,pivot,scale,tail]
  ring

private theorem test_even (d k v : ℤ) : 2 ∣ test d k v := by
  let g := (k+1)*(k+1+d)*(k+1+v)+3*(k+1)+d+v+1
  have a : 2 ∣ pivot d v-v-1 := ⟨v^2+(1-d)*v-d,by unfold pivot; ring⟩
  have b : 2 ∣ scale d k v-1 := ⟨g,by unfold scale g; ring⟩
  have c : 2 ∣ tail d k v+v+1-k :=
    ⟨(2*d+1-4*v)*k^2+(2*d^2+6*d-2-(4*d+10)*v)*k+4*d^2+5*d-13-(5*d+11)*v,
      by unfold tail;ring⟩
  have z := dvd_mul_of_dvd_right b (pivot d v-k)
  unfold test
  rw [mul_sub,mul_one] at z
  omega

theorem xxy (i j m : ℕ) (a : 1 ≤ i) (b : i < j) (c : 2 ≤ m)
    (e : Unit3 (gap i A) (gap j A) (gap m B)) : i=1 ∧ j=2 ∧ m=2 := by
  let d : ℤ := (j:ℤ)-i
  let v : ℤ := (m:ℤ)-i
  have db : 1≤d := by unfold d; omega
  have h := e.scaled_ne
  rw [sx,sx,sy,show (j:ℤ)=(i:ℤ)+d by unfold d;omega,
    show (m:ℤ)=(i:ℤ)+v by unfold v;omega,xxy_formula] at h
  obtain ⟨r,s⟩ := test_even d i v
  have dr : d ∣ 2 := by
    rw [s] at h
    rcases h with h|h
    · exact ⟨r,by linarith⟩
    exact ⟨-r,by linarith⟩
  have z := Int.le_of_dvd (by decide : (0:ℤ)<2) dr
  have u : d=1 ∨ d=2 := by omega
  have t := quadratic_gap (k:=i) (v:=v) u (by omega) (by unfold v; omega)
    (by rcases u with h1|h1 <;> rw [h1] at h ⊢ <;> omega) (by rcases u with h1|h1 <;> rw [h1] at h ⊢ <;> omega)
  unfold d v at t
  omega

end Second

end WordBases.Window.Head
