module
public import WordBases.FoldPairCatalogue

/-! The free-strip count from the recurrence by first cell, including the special value at width zero. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def number (n : ℕ) := #(catalogue 0 n)

theorem shift_count (a n : ℕ) : #(catalogue a n)=number n := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    cases n with
    | zero => simp [number,catalogue]
    | succ n =>
      rw [by_first,number,by_first]
      refine sum_congr rfl (fun k hk => ?_)
      rw [ih (n-k) (by omega) (a+k+1),ih (n-k) (by omega) (0+k+1)]

theorem number_next (n : ℕ) :
    number (n+1)=∑ k ∈ range (n+1), (k+1)*number (n-k) := by
  unfold number
  rw [by_first]
  refine sum_congr rfl (fun k hk => ?_)
  rw [shift_count (0+k+1),number]

theorem diff (n : ℕ) :
    number (n+2)=number (n+1)+(∑ k ∈ range (n+1),number (n-k))+number (n+1) := by
  conv_lhs => rw [number_next,sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,zero_add,one_mul]
  congr 1
  conv_rhs => rw [number_next,← sum_add_distrib]
  exact sum_congr rfl (fun k hk => by ring)

theorem three_term (n : ℕ) : number (n+3)+number (n+1)=3*number (n+2) := by
  have a := diff n
  have b := diff (n+1)
  rw [sum_range_succ'] at b
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,show n+1+2=n+3 by omega,show n+1+1=n+2 by omega] at b
  omega

theorem fib_step (n : ℕ) :
    Nat.fib (2*(n+3))+Nat.fib (2*(n+1))=3*Nat.fib (2*(n+2)) := by
  have x := Nat.fib_add_two (n:=2*(n+1))
  have y := Nat.fib_add_two (n:=2*(n+1)+1)
  have z := Nat.fib_add_two (n:=2*(n+2))
  rw [show 2*(n+1)+2=2*(n+2) by omega] at x
  rw [show 2*(n+1)+1+2=2*(n+2)+1 by omega,show 2*(n+1)+1+1=2*(n+2) by omega] at y
  rw [show 2*(n+2)+2=2*(n+3) by omega] at z
  omega

theorem strips (n) : number (n+1)=Nat.fib (2*(n+1)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [number_next]
    simp [number,catalogue]
  | one =>
    rw [number_next,sum_range_succ,sum_range_one]
    have z : number 1 = 1 := by rw [number_next];simp [number,catalogue]
    have y : number 0 = 1 := by simp [number,catalogue]
    rw [show 1-0=1 by decide,z,show 1-1=0 by decide,y]
    decide
  | more n f g =>
    have a := three_term n
    have b := fib_step n
    change number (n+2)=Nat.fib (2*(n+2)) at g
    change number (n+3)=Nat.fib (2*(n+3))
    omega

theorem catalogue_count (a : ℕ) (h : 0<n) : #(catalogue a n)=Nat.fib (2*n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact (shift_count a _).trans (strips k)

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
