module
public import WordBases.FoldOrbitTheorem

/-! The first admissible label and the endpoints of each arithmetic progression. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def left (d : ℕ) := (27*d^2+31-105*d)/48
def right (d : ℕ) := (27*d^2+17-73*d)/48

def first (d : ℕ) := d+3*(left d+1)
def last (d : ℕ) := d+3*right d

theorem beyond (p : 20002 ≤ d) : 10802160108+105*(d-20002) ≤ 27*d^2 := by
  have r := Nat.sub_add_cancel p
  have f := Nat.mul_le_mul_left d p
  have t := Nat.mul_le_mul_left 20002 p
  nlinarith only [p,r,f,t]

theorem left_bounds (p : 20002 ≤ d) :
    48*left d+105*d ≤ 27*d^2+31 ∧ 27*d^2+31 < 48*(left d+1)+105*d := by
  have := beyond p
  unfold left
  omega

theorem right_bounds (p : 20002 ≤ d) :
    48*right d+73*d ≤ 27*d^2+17 ∧ 27*d^2+17 < 48*(right d+1)+73*d := by
  have := beyond p
  unfold right
  omega

theorem endpoints (p : 20002 ≤ d) : left d < right d := by
  have := left_bounds p
  have := right_bounds p
  omega

theorem min_label (h : startN ≤ n) (q : Block d n) : 20002 ≤ d := by
  have := block_large h q
  have e := q.2.2
  by_contra! k
  have hd : d=20001 := by omega
  subst d
  unfold startN at h
  omega

theorem min_length (p : 20002 ≤ d) (q : Block d n) : startN ≤ n := by
  have := beyond p
  have a := q.2.1
  unfold startN
  omega

theorem block_param (p : 20002 ≤ d) :
    Block d n ↔ ∃ j, left d < j ∧ j ≤ right d ∧ n=d+3*j := by
  have := left_bounds p
  have := right_bounds p
  rw [Block]
  constructor
  · intro a
    exact ⟨(n-d)/3,by omega⟩
  rintro ⟨j,l,r,e⟩
  omega


theorem full_bounds (p : 20002 ≤ d) :
    Block d (first d) ∧ Block d (last d) ∧
    (∀ {n}, Block d n → first d ≤ n ∧ n ≤ last d) := by
  have := endpoints p
  refine ⟨(block_param p).mpr ⟨left d+1,by omega,by omega,rfl⟩,
    (block_param p).mpr ⟨right d,this,le_rfl,rfl⟩,?_⟩
  intro n h
  obtain ⟨j,_,_,_⟩ := (block_param p).mp h
  unfold first last
  omega

theorem blocks_apart (a : 20002 ≤ i) (b : i < j) : last i < first j :=
  block_order (full_bounds a).2.1 (full_bounds (by omega)).1 (by omega) b

theorem nominal_le (h : startN ≤ n) (d : ℕ) :
    nominalWidth n < d ↔ 57*d+16*n ≤ 27*d^2+17 := by
  unfold nominalWidth
  unfold startN at h
  apply sqrt_test <;> omega

theorem width_min (h : startN ≤ n) : 20001 ≤ nominalWidth n := by
  by_contra! t
  have a := (nominal_le h _).mp t
  unfold startN at h
  omega

theorem width_spec (h : startN ≤ n) (d : ℕ) :
    nominalWidth n+1=d ↔
    27*(d-1)^2+17 < 57*(d-1)+16*n ∧ 57*d+16*n ≤ 27*d^2+17 := by
  have := width_min h
  have t := nominal_le h d
  have q := nominal_le h (d-1)
  omega

theorem below_next (h : startN ≤ n) (b : Block d m) (q : m ≤ n)
    (p : 20002 ≤ d) : d ≤ nominalWidth n+1 := by
  by_contra! t
  have a := (nominal_le h _).mp (show nominalWidth n < d-1 by omega)
  have e := b.2.1
  have r : d-1+1=d := by omega
  have i := congrArg (fun x => x^2) r
  nlinarith only [p,a,e,q,r,i]

theorem complete (h : startN ≤ n) (b : Block d m) (p : d ≤ nominalWidth n) :
    m < n := by
  have k := b.2.2
  have v := (nominal_le h d).mpr
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
