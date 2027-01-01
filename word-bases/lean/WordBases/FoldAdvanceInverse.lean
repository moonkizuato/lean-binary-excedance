module
public import WordBases.FoldAdvanceSelect

/-! Counting and selection are mutual inverses on the three-point lengths. This also establishes the rank ordering of the explicit list. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem nested (p : m ≤ n) : triples m ⊆ triples n := by
  intro i t
  simp only [triples,mem_filter,mem_Icc] at t ⊢
  exact ⟨⟨t.1.1,t.1.2.trans p⟩,t.2⟩

theorem count3_mono (p : m ≤ n) : count3 m ≤ count3 n := by
  rw [evaluate,evaluate]
  exact card_le_card (nested p)

theorem count3_strict (e : 675000001 ≤ n) (t : (betweenSet n 2).ncard=3) (p : m < n) :
    count3 m < count3 n := by
  rw [evaluate,evaluate]
  refine card_lt_card ⟨nested p.le,?_⟩
  intro q
  have g := q (show n ∈ triples n by
    rw [triples,mem_filter,mem_Icc]
    exact ⟨⟨e,le_rfl⟩,t⟩)
  rw [triples,mem_filter,mem_Icc] at g
  exact p.not_ge g.1.2

theorem nth3_le (h : 0 < j) : nth3 j ≤ n ↔ j ≤ count3 n := by
  obtain ⟨e,t,g⟩ := nth3_spec h
  constructor
  · intro a
    exact g.ge.trans (count3_mono a)
  intro a
  by_contra! bad
  have := count3_strict e t bad
  omega

theorem inverse3 (e : 675000001 ≤ n) (t : (betweenSet n 2).ncard=3) :
    0 < count3 n ∧ nth3 (count3 n)=n := by
  have r := count3_strict e t (show 0 < n by omega)
  have p : 0 < count3 n := by omega
  have a := (nth3_le p).mpr (le_refl (count3 n))
  refine ⟨p,le_antisymm a ?_⟩
  by_contra! bad
  have := count3_strict e t bad
  have := (nth3_spec p).2.2
  omega

theorem nth3_iff (p : 0 < j) :
    nth3 j=n ↔ 675000001 ≤ n ∧ (betweenSet n 2).ncard=3 ∧ count3 n=j := by
  constructor
  · rintro rfl
    exact nth3_spec p
  rintro ⟨h,q,rfl⟩
  exact (inverse3 h q).2

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
