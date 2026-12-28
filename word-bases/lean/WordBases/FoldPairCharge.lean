module
public import WordBases.FoldPairWalk

/-! A split can be charged according to the number of positions before both sides can accept another cut. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

variable {v : List ℕ}

structure Bound (v : List ℕ) : Prop where
  stay : ∀ i a b, ways i a b v ≤ cap v.length (max a b-i)
  unequal : ∀ i a b, a≠b → v.length%2=0 → ways i a b v < jac v.length

theorem Bound.le (h : Bound v) (i a b) : ways i a b v ≤ jac v.length :=
  (h.stay i a b).trans (cap_le _ _)

theorem charge (h : Bound v) (l : i+j≤max (a+x) (b+y) ∨ j≤1) :
    branch i a b v x y ≤ cap (v.length+1) j := by
  unfold branch
  split
  · refine (h.stay _ _ _).trans ?_
    conv_lhs => rw [← cap_step]
    exact cap_mono (by omega)
  · exact Nat.zero_le _

theorem price_le (h : Bound v) (i a b x y) :
    branch i a b v x y ≤ jac v.length := by
  have c := charge (i:=i) (a:=a) (b:=b) (x:=x) (y:=y) (j:=1) h (by omega)
  rwa [cap_step,cap_zero] at c

theorem blocked (h : Bound v) (l : i<max a b) :
    ways i a b (w::v) ≤ cap (v.length+1) (max a b-i) := by
  by_cases e : i<a
  · rw [blocked_left e];exact charge h (by omega)
  · rw [blocked_right (by omega : i<b)];exact charge h (by omega)

theorem budget_eq (h : 2≤d) :
    budget n d=cap n d + cap n d + ∑ p ∈ range (d-1),price n d (p+1) := by
  rw [budget,sum_range_succ]
  have e : ∑ p ∈ range d, price n d p =
      (∑ p ∈ range (d-1), price n d (p+1)) + price n d 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1≤d by omega),sum_range_succ']
    rw [Nat.sub_add_cancel (by omega : 1≤d)]
  rw [e,show price n d d=cap n d by simp [price],
    show price n d 0=cap n d by simp [price]]
  omega

theorem wide (h : Bound v) (ha : a ≤ i) (hb : b ≤ i) (hd : 2≤d)
    (z : w=(i-a)+(i-b)+d) : ways i a b (w::v) ≤ budget (v.length+1) d := by
  rw [thick ha hb hd z,budget_eq hd]
  refine Nat.add_le_add (Nat.add_le_add (charge h (by omega)) (charge h (by omega))) ?_
  refine sum_le_sum (fun p hp => ?_)
  have := mem_range.mp hp
  exact charge h (by omega)

theorem cap_strict (h : n%2=0) : cap n 1 < jac n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [cap_step,cap_zero]
    exact jac_lt (by omega)

theorem miss (h : Bound v) (ha : a ≤ i) (hb : b ≤ i) (p : x=0 ∨ y=0) (k : 0<x+y)
    (even : v.length%2=0) : branch i a b v x y < jac v.length := by
  unfold branch
  split
  next z =>
    unfold fits at z
    exact h.unequal _ _ _ (by omega) even
  exact jac_pos _

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
