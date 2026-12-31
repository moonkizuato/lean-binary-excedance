module
public import WordBases.FoldFrequencyResidue

/-! The number of lengths through n with an early change from a single integer square root. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem total_formula (p : 20001 ≤ k) :
    3*total k+400040004=k^2+correction k := by
  induction k,p using Nat.le_induction with
  | base =>
    have e : correction 20001=3 := by decide
    rw [e,total,Ioc_self,sum_empty]
    decide
  | succ k p ih =>
    have f : total (k+1)=total k+size (k+1) := sum_Ioc_succ_top p _
    rw [f]
    have h : (k+1)^2=k^2+2*k+1 := by ring
    have := step p
    omega

theorem tail_reduce (h : startN ≤ n) (e : nominalWidth n+1=d) :
    tail n d=(n-d)/3-left d := by
  have b := ((width_spec h d).mp e).2
  have u := width_min h
  have p : 20002 ≤ d := by omega
  have := right_bounds p
  unfold tail
  rw [min_eq_right (by omega)]

theorem count_formula (h : startN ≤ n) (e : nominalWidth n=k) :
    3*count n+400040004=k^2+correction k+3*((n-(k+1))/3-left (k+1)) := by
  rw [count_total h,tail_reduce h rfl, e]
  have := total_formula (e ▸ width_min h)
  omega

def evaluate (n : ℕ) : ℕ :=
  if startN ≤ n then
    let k := nominalWidth n
    (k^2+correction k-400040004)/3+((n-(k+1))/3-left (k+1))
  else 0

theorem evaluate_eq (n : ℕ) : evaluate n=count n := by
  unfold evaluate
  split
  next h =>
    have := count_formula h rfl
    have := total_formula (width_min h)
    dsimp only
    omega
  next h =>
    have a : lengths n=∅ := by
      ext i
      rw [mem_lengths,iff_false_intro (notMem_empty i),iff_false]
      rintro ⟨f,g,_⟩
      omega
    rw [count,a,card_empty]

theorem exact_card (n : ℕ) :
    ((Icc startN n).filter (fun m => (early m).ncard=1)).card=evaluate n :=
  (evaluate_eq n).symm

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
