module
public import WordBases.FoldPairJacob

/-! One budget term per possible split of the next aggregate digit. The worst total is at displacement two. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def price (n d p : ℕ) := cap n (max p (d-p))
def budget (n d : ℕ) := ∑ p ∈ range (d+1), price n d p

theorem separate (h : 2*r≤d+2) (k : d≤2*r) (l : r≤d+1) :
    budget n d = (∑ p ∈ range r, cap n (d-p))+
      ∑ p ∈ range (d+1-r), cap n (r+p) := by
  unfold budget
  conv_lhs => rw [← Nat.add_sub_of_le l,sum_range_add]
  congr 1
  · refine sum_congr rfl (fun p hp => ?_)
    rw [price,max_eq_right (by have := mem_range.mp hp;omega)]
  · refine sum_congr rfl (fun p hp => ?_)
    rw [price,max_eq_left (by omega)]

theorem budget_step (n d) :
    budget n (d+1)+cap n (d-d/2)=budget n d+2*cap n (d+1) := by
  rw [separate (r:=d/2+1) (by omega) (by omega) (by omega),
      separate (d:=d) (r:=d/2+1) (by omega) (by omega) (by omega)]
  rw [sum_range_succ' (n:=d/2),sum_range_succ (n:=d/2),
    show d+1+1-(d/2+1)=(d+1-(d/2+1))+1 by omega,sum_range_succ]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
  rw [show d/2+1+(d-d/2)=d+1 by omega]
  omega

theorem budget_two (n) : budget (n+2) 2=jac (n+2) := by
  simp [budget,sum_range_succ,price,cap,step,two_mul,add_assoc,add_left_comm,add_comm]

theorem budget_mono (lo : 2≤d) : budget n (d+1) ≤ budget n d := by
  have a := budget_step n d
  by_cases e : d+1≤n
  · have c := cap_drop (n:=n-(d-d/2)) (r:=d/2+1) (by omega) (by omega)
    rw [cap,show n-(d-d/2)-(d/2+1)=n-(d+1) by omega,ite_eq_left (by omega)] at c
    rw [cap,ite_eq_left (by omega),cap,ite_eq_left e] at a
    omega
  · simp only [cap,ite_eq_right e] at a
    omega

theorem budget_three (n) : budget (n+2) 3 < jac (n+2) := by
  have h := budget_step (n+2) 2
  rw [budget_two,show 2-2/2=1 by decide,cap_step,cap_zero] at h
  cases n with
  | zero => decide
  | succ n =>
    rw [cap_step,cap_step,cap_step,cap_zero] at h
    have := jac_pos (n+1)
    rw [step (n:=n)] at h
    rw [show 2+1=3 by decide] at h
    omega

theorem budget_lt (h : 3≤d) : budget (n+2) d < jac (n+2) := by
  induction d,h using Nat.le_induction with
  | base => exact budget_three _
  | succ d hd ih => exact lt_of_le_of_lt (budget_mono (by omega)) ih

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
