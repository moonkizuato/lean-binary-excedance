module
public import WordBases.FoldMomentMark

/-! Only a split supported on two positive lengths can place a mark here. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

variable {v : List ℕ}

theorem blocked_left (h : i<a) :
    count (k+1) i a b (w::v)=arm k i a b v 0 w := by
  rw [expand,sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),Nat.sub_zero]
  intro x hx ne
  apply reject
  unfold fits
  omega

theorem blocked_right (h : i<b) :
    count (k+1) i a b (w::v)=arm k i a b v w 0 := by
  rw [expand,sum_eq_single_of_mem w (mem_range.mpr (by omega)),Nat.sub_self]
  intro x hx ne
  have := mem_range.mp hx
  apply reject
  unfold fits
  omega

theorem only_zero (k i a b v) : count (k+1) i a b (0::v)=count (k+1) (i+1) a b v := by
  rw [expand];simp [arm,fits]

theorem ends (pos : 0<w) :
    count (k+1) i a b (w::v)=arm k i a b v 0 w+arm k i a b v w 0+
      ∑ p ∈ range (w-1),arm k i a b v (p+1) (w-(p+1)) := by
  cases w with
  | zero => omega
  | succ w =>
    rw [expand,sum_range_succ,sum_range_succ']
    simp only [Nat.sub_zero,Nat.sub_self,Nat.add_sub_cancel]
    omega

theorem thin (pos : 0<w) (l : w≤(i-a)+(i-b)+1) :
    count (k+1) i a b (w::v)=arm k i a b v 0 w+arm k i a b v w 0 := by
  rw [ends pos,sum_eq_zero,add_zero]
  intro p hp
  have := mem_range.mp hp
  apply reject
  unfold fits
  omega

theorem thick (ha : a ≤ i) (hb : b ≤ i) (h : 2≤d) (z : w=(i-a)+(i-b)+d) :
    count (k+1) i a b (w::v)=arm k i a b v 0 w+arm k i a b v w 0+
      ∑ p ∈ range (d-1),arm k i a b v ((i-a)+p+1) ((i-b)+(d-1-p)) := by
  rw [ends (by omega : 0<w),show w-1=(i-a)+((d-1)+(i-b)) by omega,
      sum_range_add,sum_range_add]
  rw [sum_eq_zero (s:=range (i-a)),sum_eq_zero (s:=range (i-b)),zero_add,add_zero]
  · congr 1
    refine sum_congr rfl (fun p hp => ?_)
    have := mem_range.mp hp
    congr 1
    omega
  · intro p hp
    have := mem_range.mp hp
    apply reject
    unfold fits
    omega
  · intro p hp
    have := mem_range.mp hp
    apply reject
    unfold fits
    omega

theorem two (ha : a ≤ i) (hb : b ≤ i) (z : w=(i-a)+(i-b)+2) :
    count (k+1) i a b (w::v)=arm k i a b v 0 w+arm k i a b v w 0+
      (count (k+1) (i+1) (i+1) (i+1) v+count k (i+1) (i+1) (i+1) v) := by
  rw [thick ha hb (by decide : 2≤2) z]
  simp only [show 2-1=1 by decide,sum_range_one,add_zero,arm,
    show a+(i-a+1)=i+1 by omega,show b+(i-b+1)=i+1 by omega]
  simp [fits,ha,hb,show i<a+(i-a+1) by omega,show i<b+(i-b+1) by omega]

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
