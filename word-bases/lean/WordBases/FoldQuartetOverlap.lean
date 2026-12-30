module
public import WordBases.FoldShiftedTheorem

/-! The overlap of the two boundary weight lists. Equal lengths add a second endpoint product. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def rim (z : ℝ) (a i : ℕ) : ℝ :=
  if i ≤ a then (if i=0 ∨ i=a then z else z^2) else 0

theorem rim_border (z : ℝ) (ha : 0 < a) (e : p ∈ antidiagonal a) :
    SparseEnds.border z 0 p = rim z a p.1 ∧ SparseEnds.border z 0 p = rim z a p.2 := by
  have h := mem_antidiagonal.mp e
  rw [border_eq z (show 0 < p.1+p.2 by omega)]
  unfold outerPoint rim
  rw [ite_eq_left (by omega : p.1 ≤ a),ite_eq_left (by omega : p.2 ≤ a)]
  constructor <;> congr 1 <;> exact propext (by omega)

def inner (z : ℝ) (a c : ℕ) :=
  ∑ j ∈ range (min a c+1), rim z a j * rim z c j

theorem inner_flip (z : ℝ) (a c : ℕ) : inner z c a = inner z a c := by
  rw [inner,inner,min_comm]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem inner_range (z : ℝ) (a c : ℕ) :
    (∑ j ∈ range (a+1), rim z a j * rim z c j) = inner z a c := by
  symm
  refine sum_subset (range_mono (by omega : min a c+1 ≤ a+1)) fun j _ hj => ?_
  have h : c < j ∨ a < j := by simp only [mem_range] at hj; omega
  rcases h with v|v
  · simp [rim,v.not_ge]
  simp [rim,v.not_ge]

def bonus (z : ℝ) (a c : ℕ) :=
  1+(if a=c then (1:ℝ) else z)+((↑(min a c):ℝ)-1)*z^2

theorem inner_eq (z : ℝ) (ha : 0 < a) (hc : 0 < c) :
    inner z a c = z^2*bonus z a c := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : min a c ≠ 0)
  rw [inner,hk,sum_range_succ,sum_range_succ']
  have e : ∑ i ∈ range k, rim z a (i+1)*rim z c (i+1) = ∑ _i ∈ range k, z^4 := by
    refine sum_congr rfl fun j hj => ?_
    have h := mem_range.mp hj
    have ha' : j+1<a := by omega
    have hc' : j+1<c := by omega
    simp [rim,ha'.le,hc'.le,ha'.ne,hc'.ne]
    ring
  rw [e,sum_const,nsmul_eq_mul,card_range,bonus,hk]
  push_cast
  have l : k+1 ≤ a := by omega
  have v : k+1 ≤ c := by omega
  simp only [rim,Nat.zero_le,true_or,ite_true,l,v, Nat.succ_ne_zero, false_or]
  split_ifs <;> first | omega | ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
