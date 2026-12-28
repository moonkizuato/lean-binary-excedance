module
public import WordBases.PathChain

/-! Inserting a gap in an alternating chain realizes a pattern. A vanishing
first cut is permitted precisely when the new gap goes at the left. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {L M a : ℕ} {x b : Fin k → ℕ} {r : Fin (k+1)}

theorem Chain.past (h : Chain L M x b) (r : Fin (k+1)) (a : ℕ) (j : Fin k)
    (i : Fin (k+1)) (lt : i < r.succAbove j) : ends r a b i ≤ cuts r a x j := by
  cases i using Fin.succAboveCases r with
  | x =>
    have e : r ≤ j.castSucc := le_of_not_gt fun l =>
      lt.not_ge ((Fin.succAbove_lt_iff _ _).mpr l).le
    rw [ends_gap,cuts,move_gt lt]
    exact Nat.add_le_add_right (h.before_right e) _
  | p i =>
    have ij := Fin.succAbove_lt_succAbove_iff.mp lt
    rw [ends_other,cuts]
    exact Nat.add_le_add (h.next _ _ ij) (move_mono r a ij.le)

theorem Chain.to_gap (h : Chain L M x b) {i : Fin (k+1)} (e : i < r) :
    ends r a b i ≤ before b r := by
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e.ne
  rw [ends_other,move_lt e,add_zero]
  exact h.before_left ((Fin.succAbove_lt_iff _ _).mp e)

theorem Chain.ends_strict (h : Chain L M x b) (r : Fin (k+1)) (p : 0<a) :
    StrictMono (ends r a b) := by
  intro i j ij
  cases j using Fin.succAboveCases r with
  | x =>
    rw [ends_gap]
    exact lt_of_le_of_lt (h.to_gap ij) (by omega)
  | p j =>
    apply lt_of_le_of_lt (h.past r a j i ij)
    rw [ends_other,cuts]
    exact Nat.add_lt_add_right (h.sep j) _

theorem Chain.ends_range (h : Chain L (n-a) x b) (r : Fin (k+1)) (p : 0<a)
    (lim : a≤n) : Bounded n (ends r a b) := by
  intro i
  apply mem_Icc.mpr
  cases i using Fin.succAboveCases r with
  | x =>
    rw [ends_gap]
    have := h.before_high r
    omega
  | p j =>
    rw [ends_other]
    have := h.sep j
    have := h.high j
    unfold move
    split <;> omega

theorem Chain.cuts_range (h : Chain (floorAt r) (n-a) x b) (p : 0<a)
    (lim : a≤n) : Bounded (n-1) (cuts r a x) := by
  intro j
  apply mem_Icc.mpr
  have := h.low j
  have := h.sep j
  have := h.high j
  rw [cuts,move]
  split
  · rename_i lt
    have ne : r≠0 := by intro eq;rw [eq] at lt;exact (Fin.not_lt_zero _ lt)
    have eq : floorAt r=1 := ite_eq_right ne
    omega
  omega

theorem Chain.fits (h : Chain L M x b) (r : Fin (k+1)) (p : 0<a) :
    Fits (ends r a b) (cuts r a x) r := by
  intro j
  apply mem_Ico.mpr
  refine ⟨(prev_iff (h.ends_strict r p)).mpr (h.past r a j),?_⟩
  rw [ends_other,cuts]
  exact Nat.add_lt_add_right (h.sep j) _

theorem Chain.expand (h : Chain (floorAt r) (q+k+1-a) x b) (p : 0<a)
    (lim : a≤q+k+1) : (ends r a b,cuts r a x) ∈ patterns q k a :=
  ⟨h.ends_strict r p,h.ends_range r p lim,h.cuts_range p lim,r,h.fits r p,ends_length _ _ _⟩

end WordBases.Pieces.WindowPoly.Path
