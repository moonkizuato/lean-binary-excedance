module
public import WordBases.FoldOrbitBlocks
public import WordBases.FoldOrbitExample
public import WordBases.FoldOrbitLimit

/-! Endpoint maximizers from integer arithmetic, the complete early transition, and the two roles of the concrete counterexample. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem actual_winners (h : startN ≤ n) :
    Best n (threshold n 2) ls ↔ Three n ls ∨ ls=option n (actualIndex n) := by
  rw [(second_winners h).2,atSecond,(endpoint_indices h).2]

theorem nominal_winner (h : startN ≤ n) :
    Best n (nominal n) ls ↔ ls=option n (nominalIndex n) := by
  obtain ⟨p,g,_⟩ := nominal_spec h
  have k := (best (ls := option n (index n (nominal n))) p g).mpr
    ⟨_,index_pick p,rfl⟩
  obtain ⟨ys,_,f⟩ := nominal_unique h
  rw [← (endpoint_indices h).1]
  exact ⟨fun i => (f _ i).trans (f _ k).symm,fun e => e.symm ▸ k⟩

theorem early_exact (h : startN ≤ n) :
    (early n).ncard=nominalIndex n-actualIndex n ∧ (early n).ncard ≤ 1 ∧
    ((early n).ncard=1 ↔ ∃! d, Block d n) := by
  refine ⟨by have := gap_difference_count h;omega,at_most_one h,?_⟩
  rw [block_rule h]
  constructor
  · rintro ⟨d,p⟩
    exact ⟨d,p,fun _ q => block_unique h q p⟩
  exact ExistsUnique.exists

theorem early_move (h : startN ≤ n) (t : (early n).ncard=1) :
    early n={move n (actualIndex n)} ∧ nominalIndex n=actualIndex n+1 := by
  obtain ⟨p,_,_,e⟩ := nominal_spec h
  obtain ⟨s,q,_⟩ := second h
  have w := (in_labels q).mpr ((early_iff h).mp t)
  rw [(endpoint_indices h).2] at w
  have i := (move_spec q p s.right e w).1
  obtain ⟨z,a⟩ := Set.ncard_eq_one.mp t
  change _ ∈ early n at i
  rw [a] at i
  rw [a,Set.mem_singleton_iff.mp i,gap_difference_count h,t]
  exact ⟨rfl,rfl⟩

theorem example_indices :
    actualIndex 675054001=225011333 ∧ nominalIndex 675054001=225011334 := by
  have a : Nat.sqrt (1728*675054001+4465)=1080043 := by
    have l : 1080043 ≤ Nat.sqrt (1728*675054001+4465) := Nat.le_sqrt'.mpr (by decide)
    have r : Nat.sqrt (1728*675054001+4465) < 1080044 := Nat.sqrt_lt'.mpr (by decide)
    omega
  have b : Nat.sqrt (1728*675054001+1305)=1080043 := by
    have l : 1080043 ≤ Nat.sqrt (1728*675054001+1305) := Nat.le_sqrt'.mpr (by decide)
    have r : Nat.sqrt (1728*675054001+1305) < 1080044 := Nat.sqrt_lt'.mpr (by decide)
    omega
  rw [actualIndex,actualWidth,nominalIndex,nominalWidth,a,b]
  decide

theorem example_early :
    early 675054001={move 675054001 225011333} := by
  have h : startN ≤ 675054001 := by decide
  have t : (early 675054001).ncard=1 := by
    rw [(early_exact h).1,example_indices.1,example_indices.2]
  exact example_indices.1 ▸ (early_move h t).1

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
