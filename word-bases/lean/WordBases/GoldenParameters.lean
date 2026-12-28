module
public import WordBases.GoldenDuo

/-! Three adjacent pairs produce the one-position displacement. The parameter t starts at zero, so the smallest row is 305. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Golden
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {N A E U R D X Y Z P : ℕ}

def base (t : ℕ) := 12*t^2+30*t+17
def start (t : ℕ) := (t+1)*(base t+1)
def tip (t : ℕ) := (t+1)*(6*t+10)*(6*t+7)
def free (t : ℕ) := 72*t^4+324*t^3+522*t^2+353*t+83
def row (t : ℕ) := 2*(tip t+free t)-1

def yLen (t : ℕ) := base t+1
def xLen (t : ℕ) := (2*t+2)*base t
def zLen (t : ℕ) := (2*t+3)*base t
def xEnd (t : ℕ) := (t+1)*(6*t+7)
def zEnd (t : ℕ) := (t+1)*(6*t+10)

theorem mid (t : ℕ) : row t+1=2*(tip t+free t) := by
  unfold row free
  omega

theorem odd_row (t : ℕ) : Odd (row t) := by
  have m := mid t
  exact ⟨tip t+free t-1,by omega⟩

theorem factored (t : ℕ) : row t+1=base t*(base t+1) := by
  rw [mid]
  unfold base tip free
  ring

theorem bridge_id (t : ℕ) :
    tip t=start t+yLen t+xLen t ∧ tip t=start t+1+zLen t := by
  unfold tip start yLen xLen zLen base
  constructor <;> ring

theorem bounds (t : ℕ) : 2≤start t ∧ start t+1<tip t ∧ 0<free t ∧ tip t<row t := by
  have lo : 2≤start t := by unfold start base; nlinarith
  have z : 0<zLen t := by unfold zLen base;positivity
  have sz : 0<free t := by unfold free;positivity
  have a := (bridge_id t).2
  have r := mid t
  omega

def leftDuo (t : ℕ) := glue (duo (start t+yLen t) (yLen t) (t+2))
    (duo (tip t) (xLen t) (xEnd t))
def rightDuo (t : ℕ) := duo (tip t) (zLen t) (zEnd t)

theorem left_good (t : ℕ) :
    Span (start t) (tip t) (leftDuo t) ∧ tally (row t) (leftDuo t)=0 := by
  have e := (bridge_id t).1
  have a : 0<t+2 := by omega
  have b : t+2<yLen t := by unfold yLen base;omega
  have c : 0<xEnd t := by unfold xEnd;positivity
  have d : xEnd t<xLen t := by unfold xEnd xLen base;nlinarith
  have ay := pair_span a b (show yLen t≤start t+yLen t by omega)
  have ax := pair_span c d (show xLen t≤tip t by omega)
  rw [Nat.add_sub_cancel] at ay
  rw [show tip t-xLen t=start t+yLen t by omega] at ax
  refine ⟨ay.glue ax (by decide) (by decide),?_⟩
  rw [leftDuo,tally_glue]
  have y := adjacent_zero a b (D:=base t) (show row t+1=yLen t*base t by
    rw [factored];unfold yLen;ring) (show start t+yLen t=(t+2)*(base t+1) by
    unfold start yLen;ring) (by omega)
  have x := adjacent_zero c d (D:=6*t+9) (show row t+1=xLen t*(6*t+9) by
    rw [factored];unfold xLen base;ring) (show tip t=xEnd t*(6*t+9+1) by
    unfold tip xEnd;ring) (by omega)
  rw [y,x,add_zero]

theorem right_good (t : ℕ) :
    Span (start t+1) (tip t) (rightDuo t) ∧ tally (row t) (rightDuo t)=0 := by
  have e := (bridge_id t).2
  have c : 0<zEnd t := by unfold zEnd;positivity
  have d : zEnd t<zLen t := by unfold zEnd zLen base;nlinarith
  have az := pair_span c d (show zLen t≤tip t by omega)
  rw [show tip t-zLen t=start t+1 by omega] at az
  refine ⟨az,?_⟩
  exact adjacent_zero c d (D:=6*t+6) (by rw [factored];unfold zLen base;ring)
    (by unfold tip zEnd;ring) (by omega)

end WordBases.Pieces.WindowPoly.Path.Shift.Golden
