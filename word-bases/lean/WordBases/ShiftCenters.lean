module
public import WordBases.ShiftFour

/-! For slope six a movable left endpoint leaves room for any number of symmetric pairs. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}

namespace RangeFamily
variable {N H x p k i j : ℕ}

def start (s u : ℕ) := 12*(s-u)
def tip (s : ℕ) := 12*s+6
def mid (s u : ℕ) := 42*s+7*u+24
def evenStrip (s u : ℕ) := three (line s) (start s u) (tip s) (mid s u)

theorem even_ok (h : u≤s) : Center (line s) (start s u) (evenStrip s u) := by
  have l : start s u<tip s := by unfold start tip;omega
  have m : tip s<mid s u := by unfold mid tip;omega
  have z : mid s u≤line s-tip s := by unfold mid line tip;omega
  refine ⟨three_span l m z,?_,?_⟩
  · intro i
    fin_cases i <;> simp [evenStrip,three,line,tip];omega
  apply three_score (line_odd s) l m z (b:=6) (p:=2*u+1)
  · unfold line tip;omega
  · unfold start tip;omega
  unfold line mid start tip;omega

theorem even_read (e : evenStrip s u=evenStrip s v) : u=v := by
  have z : mid s u=mid s v := congrArg (fun C : Strip 3 => (C 1).hi) e
  unfold mid at z
  omega

def oddStrip (s u w : ℕ) : Strip 4 :=
  let a := start s u
  let b := tip s
  let c := b+(2*u+1)
  let h := c+(30*s+5*u+17)
  ![⟨a,b-1,b⟩,⟨b,b,c⟩,⟨c,c+w,h⟩,⟨h,line s-(c+w),line s-a⟩]

theorem odd_span (h : u≤s) (hw : w≤s) :
    Span (start s u) (line s-start s u) (oddStrip s u w) := by
  constructor
  · intro i
    fin_cases i <;> simp [oddStrip,line,tip,start] <;> omega
  · intro i e
    have : i=0 := Fin.ext e
    rw [this];rfl
  · intro i e
    have : i=3 := Fin.ext (by omega)
    rw [this];rfl
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | simp at e

theorem odd_zero (h : u≤s) (hw : w≤s) : tally (line s) (oddStrip s u w)=0 := by
  let N := line s
  let a := start s u
  let b := tip s
  let p := 2*u+1
  let c := b+p
  let m := c+(30*s+5*u+17)
  have left : b-a=6*p := by unfold b a start tip p;omega
  have len : N-a-m=m-c := by unfold N m c b a p start line tip;omega
  have cap : c+w≤N := by unfold N c b p line tip;omega
  have z := twice (show 1≤b by unfold b tip;omega)
    (show N+1=(6+1)*b by unfold N b line tip;omega) p
  rw [tally,Fin.sum_univ_four]
  change ((b-a:ℕ):ℤ)*alt N (b-1)+((c-b:ℕ):ℤ)*alt N b+
    ((m-c:ℕ):ℤ)*alt N (c+w)+((N-a-m:ℕ):ℤ)*alt N (N-(c+w))=0
  rw [reflected_alt (line_odd s) cap,left,len,show c-b=p by unfold c;omega,z]
  ring

theorem odd_ok (h : u≤s) (hw : w≤s) : Center (line s) (start s u) (oddStrip s u w) := by
  refine ⟨odd_span h hw,?_,odd_zero h hw⟩
  intro i
  fin_cases i <;> simp [oddStrip,line,tip,start];omega

theorem odd_read (e : oddStrip s u w=oddStrip s v r) : u=v ∧ w=r := by
  have l : tip s+(2*u+1)=tip s+(2*v+1) := congrArg (fun C : Strip 4 => (C 1).hi) e
  have z : tip s+(2*u+1)+w=tip s+(2*v+1)+r := congrArg (fun C : Strip 4 => (C 2).cut) e
  omega

end RangeFamily

end WordBases.Pieces.WindowPoly.Path.Shift
