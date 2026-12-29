module
public import WordBases.FoldMomentDelay

/-! At displacement d each split has one price. Only an interior split can have an extra marked cut. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def price (k n d p : ℕ) := room k n (max p (d-p))
def budget (k n d : ℕ) := ∑ p ∈ range (d+1), price k n d p

theorem separate (h : 2*r≤d+2) (lower : d≤2*r) (l : r≤d+1) :
    budget k n d = (∑ p ∈ range r, room k n (d-p))+
      ∑ p ∈ range (d+1-r), room k n (r+p) := by
  unfold budget
  conv_lhs => rw [← Nat.add_sub_of_le l,sum_range_add]
  congr 1
  · refine sum_congr rfl (fun p hp => ?_)
    rw [price,max_eq_right (by have := mem_range.mp hp;omega)]
  · refine sum_congr rfl (fun p hp => ?_)
    rw [price,max_eq_left (by omega)]

theorem budget_step (k n d) :
    budget k n (d+1)+room k n (d-d/2)=budget k n d+2*room k n (d+1) := by
  rw [separate (r:=d/2+1) (by omega) (by omega) (by omega),
      separate (d:=d) (r:=d/2+1) (by omega) (by omega) (by omega)]
  rw [sum_range_succ' (n:=d/2),sum_range_succ (n:=d/2),
    show d+1+1-(d/2+1)=(d+1-(d/2+1))+1 by omega,sum_range_succ]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
  rw [show d/2+1+(d-d/2)=d+1 by omega]
  omega

theorem budget_eq (h : 2≤d) :
    budget k n d=room k n d + room k n d + ∑ p ∈ range (d-1),price k n d (p+1) := by
  rw [budget,sum_range_succ]
  have e : ∑ p ∈ range d, price k n d p =
      (∑ p ∈ range (d-1), price k n d (p+1)) + price k n d 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1≤d by omega),sum_range_succ']
    rw [Nat.sub_add_cancel (by omega : 1≤d)]
  rw [e,show price k n d d=room k n d by simp [price],
    show price k n d 0=room k n d by simp [price]]
  omega

def inside (k n d : ℕ) := ∑ p ∈ range (d-1),price k n d (p+1)
def boundSum (k n d : ℕ) := budget (k+1) n d + inside k n d

theorem outer_inner (h : 2≤d) :
    budget k n d = 2*room k n d + inside k n d := by
  rw [budget_eq h,inside,two_mul]

theorem decreasing (h : 2≤d) :
    boundSum k n (d+1) ≤ boundSum k n d := by
  have a := budget_step (k+1) n d
  have b := budget_step k n d
  rw [outer_inner (by omega : 2≤d+1), outer_inner h] at b
  have := trade (n:=n) k h
  unfold boundSum
  omega

theorem down (ha : 2≤r) (hb : r≤d) : boundSum k n d ≤ boundSum k n r := by
  induction d,hb using Nat.le_induction with
  | base => exact le_rfl
  | succ d l ih => exact (decreasing (by omega)).trans ih

theorem at_two (k n) : boundSum k (n+1) 2=coeff (k+1) (n+1) := by
  rw [boundSum,outer_inner (by decide : 2≤2),coeff_next]
  simp only [inside,show 2-1=1 by decide,sum_range_one,price,zero_add,
    max_self,room_step,room_zero]
  omega

theorem strict (h : k≤n) (e : n≠1 ∨ k≠0) (l : 3≤d) :
    boundSum k (n+1) d < coeff (k+1) (n+1) := by
  rw [← at_two]
  refine lt_of_le_of_lt (down (by decide : 2≤3) l) ?_
  cases n with
  | zero => have : k=0 := by omega
            subst k;decide
  | succ n =>
    have a := budget_step (k+1) (n+2) 2
    have b := budget_step k (n+2) 2
    have z := trade_lt h (by omega)
    rw [show 2+1=3 by decide,show 2-2/2=1 by decide] at a b
    rw [outer_inner (by decide : 2≤3),outer_inner (by decide : 2≤2)] at b
    change boundSum k (n+2) 3 < boundSum k (n+2) 2
    unfold boundSum
    omega

theorem total (h : 2≤d) : boundSum k (n+1) d ≤ coeff (k+1) (n+1) := by
  rw [← at_two]
  exact down le_rfl h

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
