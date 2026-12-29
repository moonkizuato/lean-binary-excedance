module
public import WordBases.FoldMomentTilt

/-! An exact recurrence for the extremal mass after clearing denominators. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

theorem vanish (h : n<k) : coeff k n=0 := by
  rw [← value n k 0,count]
  apply sum_eq_zero
  rintro ⟨u,t⟩ m
  have l := (mem_choices ..).mp m
  have s := l.1
  rw [List.length_replicate] at s
  exact Nat.choose_eq_zero_of_lt ((common_le u t).trans_lt (by omega))

def shifted (k n : ℕ) := if k=0 then 0 else coeff (k-1) n

theorem column (n k) :
    coeff k (n+2)=coeff k (n+1)+2*coeff k n+shifted k (n+1) := by
  cases k with
  | zero => simp [base,Collision.step,shifted]
  | succ k => simp [step,shifted]

theorem extend (a b n r) :
    (∑ k ∈ range (n+r+1), tilt a b (n+r) k * coeff k n) =
    b^r*majorant (tilt a b n) n := by
  rw [majorant,mul_sum]
  symm
  refine (sum_congr rfl (g:=fun k => tilt a b (n+r) k * coeff k n) ?_).trans ?_
  · intro k hk
    have := mem_range.mp hk
    rw [tilt,tilt,show n+r-k=n-k+r by omega,pow_add]
    ring
  refine sum_subset (range_mono (by omega)) ?_
  intro k hk ne
  rw [mem_range] at ne
  rw [vanish (by omega : n<k),mul_zero]

theorem shift_sum (a b n) :
    (∑ k ∈ range (n+2+1), tilt a b (n+2) k * shifted k (n+1)) =
    (a-b)*majorant (tilt a b (n+1)) (n+1) := by
  rw [sum_range_succ',majorant,mul_sum,shifted,ite_eq_left rfl,mul_zero,add_zero]
  apply sum_congr rfl
  intro k hk
  rw [shifted,ite_eq_right (by omega),Nat.add_sub_cancel,tilt,tilt,
     show n+2-(k+1)=n+1-k by omega,pow_succ]
  ring

def eval (a b n : ℕ) := majorant (tilt a b n) n

theorem rec_eval (h : b≤a) (n) :
    eval a b (n+2)=a*eval a b (n+1)+2*b^2*eval a b n := by
  unfold eval
  have e : (∑ k ∈ range (n+2+1), tilt a b (n+2) k * coeff k (n+1)) =
      b*majorant (tilt a b (n+1)) (n+1) := by
    simpa only [pow_one] using extend a b (n+1) 1
  conv_lhs =>
    rw [majorant]
    arg 2
    ext k
    rw [column,mul_add,mul_add,mul_left_comm _ 2]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,e,extend a b n 2,shift_sum]
  have r : b+(a-b)=a := Nat.add_sub_of_le h
  calc
    _ = (b+(a-b))*majorant (tilt a b (n+1)) (n+1)+
        2*b^2*majorant (tilt a b n) n := by ring
    _ = _ := by rw [r]

theorem empty (a b) : peak a b 0=1 := by
  simp [peak,majorant,tilt,base,jac]

theorem single (h : b≤a) : peak a b 1=a^2 := by
  simp [peak,majorant,sum_range_succ,tilt,first,base,jac,Nat.add_sub_of_le h,pow_two]

theorem rec_peak (h : b≤a) (n) :
    peak a b (n+2)=a^2*peak a b (n+1)+2*a^2*b^2*peak a b n := by
  change a^(n+2)*eval a b (n+2)=a^2*(a^(n+1)*eval a b (n+1))+2*a^2*b^2*(a^n*eval a b n)
  rw [rec_eval h]
  ring

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
