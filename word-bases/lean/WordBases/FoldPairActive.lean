module
public import WordBases.FoldPairCharge

/-! Only the two-unit case can attain the upper bound. An even residual length costs at least one choice when the endpoints differ. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

variable {v : List ℕ}

theorem link (n) : jac (n+1)=jac n+2*cap (n+1) 2 := by
  cases n with
  | zero => decide
  | succ n => rw [step,cap_step,cap_step,cap_zero]

theorem gap_even (h : (n+1)%2=0) : cap (n+1) 3 < cap (n+1) 2 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [cap_step,cap_step,cap_step,cap_step,cap_zero]
    exact cap_strict (by omega)

theorem too_wide (l : 3≤d) : budget (n+1) d < jac (n+1) := by
  cases n with
  | zero =>
    have : budget 1 d ≤ budget 1 3 := by
      induction d,l using Nat.le_induction with
      | base => exact le_rfl
      | succ d hd ih => exact le_trans (budget_mono (by omega)) ih
    exact lt_of_le_of_lt this (by decide)
  | succ n => exact budget_lt l

theorem thin_lt (h : Bound v) (ha : a ≤ i) (hb : b ≤ i)
    (l : w≤(i-a)+(i-b)+1) : ways i a b (w::v) < jac (v.length+1) := by
  by_cases e : w=0
  · rw [e,only_zero]
    cases v with
    | nil => simp [ways,show a≠i+1 by omega,jac]
    | cons y v =>
      exact lt_of_le_of_lt (h.le _ _ _) (jac_lt (by simp))
  rw [thin (by omega : 0<w) l]
  have jj := jac_twice v.length
  by_cases ev : v.length%2=0
  · have f := miss (x:=0) (y:=w) h ha hb (by omega) (by omega) ev
    have g := miss (x:=w) (y:=0) h ha hb (by omega) (by omega) ev
    omega
  have f := price_le h i a b 0 w
  have g := price_le h i a b w 0
  omega

theorem active (h : Bound v) (ha : a ≤ i) (hb : b ≤ i) (w : ℕ) :
    ways i a b (w::v) ≤ jac (v.length+1) ∧
    (ways i a b (w::v)=jac (v.length+1) →
      w=(i-a)+(i-b)+2 ∧ ((v.length+1)%2=0 → a=b) ∧
      ways (i+1) (i+1) (i+1) v=jac v.length) := by
  by_cases l : w≤(i-a)+(i-b)+1
  · have := thin_lt h ha hb l
    exact ⟨this.le,fun e => (this.ne e).elim⟩
  by_cases r : (i-a)+(i-b)+3≤w
  · have g := wide h ha hb (d:=w-((i-a)+(i-b))) (w:=w) (by omega) (by omega)
    have z := lt_of_le_of_lt g (too_wide (by omega))
    exact ⟨z.le,fun e => (z.ne e).elim⟩
  have z : w=(i-a)+(i-b)+2 := by omega
  have f := charge (x:=0) (y:=w) (a:=a) (b:=b) (i:=i) (j:=2) h (by omega)
  have g := charge (x:=w) (y:=0) (a:=a) (b:=b) (i:=i) (j:=2) h (by omega)
  have m := h.le (i+1) (i+1) (i+1)
  have q := link v.length
  rw [two ha hb z]
  refine ⟨by omega, fun e => ⟨z,?_,by omega⟩⟩
  intro ev
  have l3 := gap_even ev
  by_cases c : a < i
  · have := charge (x:=0) (y:=w) (a:=a) (b:=b) (i:=i) (j:=3) h (by omega)
    omega
  by_cases c : b < i
  · have := charge (x:=w) (y:=0) (a:=a) (b:=b) (i:=i) (j:=3) h (by omega)
    omega
  omega

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
