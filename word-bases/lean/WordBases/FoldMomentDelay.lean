module
public import WordBases.FoldMomentSeries

/-! Loss of available positions before the next possible common cut. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def room (k n r : ℕ) := if r≤n then coeff k (n-r) else 0

theorem room_zero (k n) : room k n 0=coeff k n := by simp [room]

theorem room_mono (h : r≤s) : room k n s ≤ room k n r := by
  unfold room
  split_ifs <;> first | exact mono _ (by omega) | omega

theorem room_step (k n r) : room k (n+1) (r+1)=room k n r := by simp [room]

theorem room_le (k n r) : room k n r ≤ coeff k n := by
  rw [← room_zero];exact room_mono (by omega)

theorem room_base (n r) : room 0 n r=cap n r := rfl

theorem coeff_next (k n) :
    coeff (k+1) (n+1)=coeff (k+1) n+2*room (k+1) (n+1) 2+coeff k n := by
  cases n with
  | zero => rw [first,none];simp [room]
  | succ n => rw [step,room_step,room_step,room_zero]

theorem room_next (h : 0<d) (l : d≤n) :
    room (k+1) n (d-1)=room (k+1) n d+2*room (k+1) n (d+1)+room k n d := by
  have a : room (k+1) n (d+1)=room (k+1) (n-d+1) 2 := by
    unfold room
    rw [show n-(d+1)=n-d+1-2 by omega]
    split_ifs <;> omega
  rw [a,room,ite_eq_left (by omega),show n-(d-1)=n-d+1 by omega,coeff_next]
  simp [room,l]

theorem trade (k : ℕ) (l : 2≤d) :
    2*room (k+1) n (d+1)+2*room k n d ≤
    room (k+1) n (d-d/2)+room k n (d-d/2) := by
  by_cases h : d≤n
  · have z := room_next (k:=k) (by omega : 0<d) h
    have := room_mono (k:=k+1) (n:=n) (show d-d/2≤d-1 by omega)
    have := room_mono (k:=k) (n:=n) (show d-d/2≤d by omega)
    omega
  simp only [room,ite_eq_right h,ite_eq_right (show ¬d+1≤n by omega)]
  omega

theorem trade_lt (h : k≤n+1) (e : n≠0 ∨ k≠0) :
    2*room (k+1) (n+2) 3+2*room k (n+2) 2 <
    room (k+1) (n+2) 1+room k (n+2) 1 := by
  have z := room_next (k:=k) (n:=n+2) (by decide : 0<2) (by omega)
  rw [show 2-1=1 by decide,show 2+1=3 by decide] at z
  have r : room k (n+2) 2 < room k (n+2) 1 := by
    rw [room_step,room_step,room_step,room_zero,room_zero]
    by_cases l : n=0
    · have : k=1 := by omega
      subst n k;decide
    exact greater (by omega) h
  omega

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
