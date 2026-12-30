module
public import WordBases.FoldPeakCaps

/-! The split sum decreases after displacement two. Above length three the first decrease is strict. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {n d r : ℕ}

def price (z : ℝ) (n d p : ℕ) := cap z n (max p (d-p))
def budget (z : ℝ) (n d : ℕ) := ∑ p ∈ range (d+1), price z n d p

theorem separate (h : 2*r≤d+2) (k : d≤2*r) (l : r≤d+1) :
    budget z n d = (∑ p ∈ range r, cap z n (d-p))+
      ∑ p ∈ range (d+1-r), cap z n (r+p) := by
  unfold budget
  conv_lhs => rw [← Nat.add_sub_of_le l,sum_range_add]
  congr 1
  · refine sum_congr rfl (fun p hp => ?_)
    rw [price,max_eq_right (by have := mem_range.mp hp;omega)]
  · refine sum_congr rfl (fun p hp => ?_)
    rw [price,max_eq_left (by omega)]

theorem budget_step (z : ℝ) (n d) :
    budget z n (d+1)+cap z n (d-d/2)=budget z n d+2*cap z n (d+1) := by
  rw [separate (r:=d/2+1) (by omega) (by omega) (by omega),
      separate (d:=d) (r:=d/2+1) (by omega) (by omega) (by omega)]
  rw [sum_range_succ' (n:=d/2),sum_range_succ (n:=d/2),
    show d+1+1-(d/2+1)=(d+1-(d/2+1))+1 by omega,sum_range_succ]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
  rw [show d/2+1+(d-d/2)=d+1 by omega]
  ring

theorem Zone.budget_step (h : Zone z) (n : ℕ) (e : 2 ≤ d) :
    budget z n (d+1) ≤ budget z n d := by
  have p := h.cap_twice n (d-d/2)
  have q := h.anti n (show d-d/2+2≤d+1 by omega)
  linarith [FiniteTilt.budget_step z n d]

theorem Zone.budget_le (h : Zone z) (n : ℕ) (e : 2 ≤ r) (f : r ≤ d) :
    budget z n d ≤ budget z n r := by
  induction d,f using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih => exact (h.budget_step _ (by omega)).trans ih

theorem Zone.strict (h : Zone z) (hn : 4 ≤ n) (e : 3 ≤ d) :
    budget z n d < budget z n 2 := by
  refine lt_of_le_of_lt (h.budget_le _ (by omega) e) ?_
  have p := FiniteTilt.budget_step z n 2
  rw [show 2-2/2=1 by decide,cap_le z (by omega), cap_le z (by omega),
      show 2+1=3 by decide] at p
  have q := h.strict_two (n-4)
  rw [show n-4+1=n-3 by omega,show n-4+3=n-1 by omega] at q
  linarith

theorem budget_two (z : ℝ) (hn : 4 ≤ n) : z^2 * budget z n 2 = A z n := by
  simp [budget,price,sum_range_succ]
  rw [cap_le z (by omega),cap_le z (by omega),
      D_eq z (by omega),D_eq z (by omega)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2≤n by omega)
  rw [show j+2-2=j by omega,show j+2-1=j+1 by omega,
    show A z (j+2)=z^2*(A z (j+1)+2*A z j) by rw [A]]
  ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
