module
public import WordBases.FoldDiluteSequence
public import WordBases.FoldEndsTransition

/-! Identification of the first switch with the exact sparse-end theorem. This case needs no asymptotic argument. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open Moment SparseEnds

theorem endpoint_switch (h : 1429155 ≤ n) : Switch n 1 (SparseEnds.crossing n) := by
  have hn : 2 ≤ n := by omega
  obtain ⟨p,_,_⟩ := SparseEnds.crossing_spec h
  obtain ⟨l,r,e,_⟩ := halves (by omega : 3 ≤ n)
  obtain ⟨_,w⟩ := SparseEnds.at_crossing h
  have a := SparseEnds.ends_length hn
  have b := (challenger_length l r).trans e
  have s := ends_count hn
  have t := challenger_count l r
  refine ⟨p,⟨_,a,(w _ a).mpr (Or.inl rfl),s⟩,
    ⟨_,b,(w _ b).mpr (Or.inr (Or.inl rfl)),t⟩,?_,?_,?_⟩
  · intro ls g f
    rcases (w _ g).mp f with rfl|rfl|rfl
    · exact Or.inl s
    · exact Or.inr t
    exact Or.inr (challenger_count r l)
  · intro x hx q ls g f
    have u := (SparseEnds.fixed_length h hx).2.1.mpr q
    rw [(u ls g).mp f,s]
  intro y q ls g f
  by_contra! bad
  have a := (SparseEnds.sparse (p.trans q) hn g (by omega)).1
  rw [f] at a
  exact ((SparseEnds.fixed_length h (p.trans q)).2.2.mpr q).not_ge a

theorem first_threshold (h : 1429155 ≤ n) :
    threshold n 1 = SparseEnds.crossing n :=
  (endpoint_switch h).value

theorem first_segment (h : 1429155 ≤ n) : Segment n 1 := by
  refine ⟨by omega,fun r hr q => ?_⟩
  rw [show r=1 by omega,first_threshold h]
  exact endpoint_switch h

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
