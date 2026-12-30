module
public import WordBases.FoldQuartetEnd

/-! A pair of successive single-row moves can reverse the row order. The two orientations contribute equally after summing over the starting boundary. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem pair_swap (z : ℝ) (hc : 0 < c) (i : ℕ) (p : State) :
    pairCost z i c p.swap = pairCost z i c p := by
  rw [pairCost,pairCost,← Nat.sum_antidiagonal_swap
    (f:=fun q => bridge z i c p.swap q * SparseEnds.border z 0 q)]
  refine sum_congr rfl fun q hq => ?_
  have j : q.swap ∈ antidiagonal c := mem_antidiagonal.mpr
    ((Nat.add_comm _ _).trans (mem_antidiagonal.mp hq))
  rw [(rim_border z hc j).1,(rim_border z hc hq).2]
  have h : bridge z i c p.swap q.swap=bridge z i c p q := by
    have a : ready i p.swap ↔ ready i p := and_comm
    have b : ready c q.swap ↔ ready c q := and_comm
    have d : SparseEnds.link i c p.swap q.swap ↔ SparseEnds.link i c p q := or_comm
    simp only [bridge,a,b,d]
  rw [h]
  rfl

theorem pair_two (z : ℝ) (hc : 0 < c) (d : p.2 ≤ i) (f : p.1=i+1+j) :
    pairCost z i c p = z*rim z c j := by
  rw [← pair_swap z hc i p]
  exact pair_one z hc d f

theorem cross_sum (z : ℝ) (ha : 0 < a) (c : ℕ) :
    ∑ p ∈ antidiagonal a, SparseEnds.border z 0 p*(rim z c p.1+rim z c p.2) =
    2*inner z a c := by
  simp only [mul_add,sum_add_distrib]
  rw [← Nat.sum_antidiagonal_swap (f:=fun p => SparseEnds.border z 0 p * rim z c p.2)]
  have h : (∑ p ∈ antidiagonal a, rim z a p.1*rim z c p.1) = inner z a c := by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,← inner_range z a c]
  rw [two_mul,← h]
  refine congrArg₂ (·+·) (sum_congr rfl fun p hp => ?_) (sum_congr rfl fun p hp => ?_)
  · rw [(rim_border z ha hp).1]
  have j : p.swap ∈ antidiagonal a := mem_antidiagonal.mpr
    ((Nat.add_comm _ _).trans (mem_antidiagonal.mp hp))
  rw [(rim_border z ha j).2]
  rfl

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
