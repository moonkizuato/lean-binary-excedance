module
public import WordBases.FoldMomentWalk

/-! A delayed completion cannot have more marked common cuts in aggregate than the aligned all-two vector. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

variable {v : List ℕ}

def Holds (v : List ℕ) := ∀ k i a b, count k i a b v ≤ room k v.length (max a b-i)

theorem charge (h : Holds v) (one : x=0 ∨ y=0)
    (l : i+j≤max (a+x) (b+y) ∨ j≤1) :
    arm k i a b v x y ≤ room (k+1) (v.length+1) j := by
  unfold arm
  split
  · rw [add_zero]
    refine (h _ _ _ _).trans ?_
    conv_lhs => rw [← room_step]
    exact room_mono (by omega)
  · exact Nat.zero_le _

theorem small (h : Holds v) (one : x=0 ∨ y=0) :
    arm k i a b v x y ≤ coeff (k+1) v.length := by
  have e := charge (k:=k) (a:=a) (b:=b) (i:=i) (j:=1) h one (by omega)
  rwa [room_step,room_zero] at e

theorem double (h : Holds v) (l : i+j≤max (a+x) (b+y) ∨ j≤1) :
    arm k i a b v x y ≤ room (k+1) (v.length+1) j + room k (v.length+1) j := by
  unfold arm
  split
  · refine Nat.add_le_add ((h _ _ _ _).trans ?_) ?_
    · conv_lhs => rw [← room_step]
      exact room_mono (by omega)
    split
    · exact Nat.zero_le _
    refine (h _ _ _ _).trans ?_
    conv_lhs => rw [← room_step]
    exact room_mono (by omega)
  · exact Nat.zero_le _

theorem blocked (h : Holds v) (l : i<max a b) :
    count (k+1) i a b (w::v) ≤ room (k+1) (v.length+1) (max a b-i) := by
  by_cases e : i<a
  · rw [blocked_left e];exact charge h (by omega) (by omega)
  · rw [blocked_right (by omega : i<b)];exact charge h (by omega) (by omega)

theorem wide (h : Holds v) (ha : a ≤ i) (hb : b ≤ i) (hd : 2≤d)
    (z : w=(i-a)+(i-b)+d) :
    count (k+1) i a b (w::v) ≤ boundSum k (v.length+1) d := by
  rw [thick ha hb hd z,boundSum,budget_eq hd,inside,add_assoc (_+_) _ _,← sum_add_distrib]
  refine Nat.add_le_add (Nat.add_le_add (charge h (by omega) (by omega))
    (charge h (by omega) (by omega))) ?_
  refine sum_le_sum (fun p hp => ?_)
  have := mem_range.mp hp
  exact double h (by omega)

theorem narrow (h : Holds v) (l : w≤(i-a)+(i-b)+1) :
    count (k+1) i a b (w::v) ≤ 2*coeff (k+1) v.length := by
  rw [two_mul]
  by_cases e : w=0
  · rw [e,only_zero]
    exact ((h _ _ _ _).trans (room_le ..)).trans (Nat.le_add_right ..)
  rw [thin (by omega : 0<w) l]
  exact Nat.add_le_add (small h (by omega)) (small h (by omega))

theorem holds (v) : Holds v := by
  induction v with
  | nil =>
    intro k i a b
    cases k with
    | zero => rw [plain,room_base]; exact (bound []).stay _ _ _
    | succ k => rw [stop];omega
  | cons w v h =>
    intro k i a b
    cases k with
    | zero => rw [plain,room_base];exact (bound (w::v)).stay _ _ _
    | succ k =>
      by_cases l : i<max a b
      · exact blocked h l
      rw [List.length_cons,show max a b-i=0 by omega,room_zero]
      by_cases t : w≤(i-a)+(i-b)+1
      · exact (narrow h t).trans (twice ..)
      exact (wide h (by omega) (by omega) (d:=w-((i-a)+(i-b))) (by omega) (by omega)).trans
        (total (by omega))

theorem le (k i a b v) : count k i a b v ≤ coeff k v.length :=
  ((holds v) k i a b).trans (room_le ..)

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
