module
public import WordBases.FoldDiluteTheorem

/-! At a cut between two positive sites, the unused slots bound both exceptional sets for a single-row step. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

abbrev core (s j i : ℕ) := {p ∈ SparseEnds.cut s j | ready i p}

def loss (s j i : ℕ) := (i-j)-#(core s j i)

theorem capacity (s j i : ℕ) : #(core s j i)+loss s j i=i-j :=
  Nat.add_sub_of_le (cut_count s i j)

theorem interval_one (s j i : ℕ) :
    #{p ∈ antidiagonal s | j < p.1 ∧ p.1 ≤ i} ≤ i-j := by
  conv_rhs => rw [← card_range (i-j)]
  refine card_le_card_of_injOn (fun p => i-p.1) ?_ ?_
  · intro p hp
    simp only [mem_coe,mem_filter,mem_range] at hp ⊢
    omega
  intro p hp q hq e
  simp only [mem_coe,mem_filter,mem_antidiagonal] at hp hq
  dsimp at e
  exact Prod.ext (by omega) (by omega)

theorem interval_two (s j i : ℕ) :
    #{p ∈ antidiagonal s | j < p.2 ∧ p.2 ≤ i} ≤ i-j := by
  conv_rhs => rw [← card_range (i-j)]
  refine card_le_card_of_injOn (fun p => i-p.2) ?_ ?_
  · intro p hp
    simp only [mem_coe,mem_filter,mem_range] at hp ⊢
    omega
  intro p hp q hq e
  simp only [mem_coe,mem_filter,mem_antidiagonal] at hp hq
  dsimp at e
  exact Prod.ext (by omega) (by omega)

theorem excess {D : Finset State} (sub : D ⊆ antidiagonal s)
    (dis : ∀ p ∈ D, p ∉ core s j i)
    (inside : ∀ p ∈ D, (j < p.1 ∧ p.1 ≤ i) ∨ (j < p.2 ∧ p.2 ≤ i)) :
    #D ≤ 2*loss s j i := by
  let L := {p ∈ antidiagonal s | j < p.1 ∧ p.1 ≤ i}
  let R := {p ∈ antidiagonal s | j < p.2 ∧ p.2 ≤ i}
  have eq : L ∩ R=core s j i := by
    ext p
    simp only [L,R,mem_inter,mem_filter,core,SparseEnds.cut,ready,past]
    tauto
  have a : D ∪ core s j i ⊆ L ∪ R := by
    intro p hp
    rcases mem_union.mp hp with t|t
    · simp only [L,R,mem_union,mem_filter,sub t,true_and]
      exact inside p t
    rw [← eq] at t
    exact mem_union_left _ (mem_inter.mp t).1
  have d : Disjoint D (core s j i) := disjoint_left.mpr (fun {_} p q => dis _ p q)
  have b := card_le_card a
  rw [card_union_of_disjoint d] at b
  have t := card_union_add_card_inter L R
  rw [eq] at t
  have u : #L ≤ i-j := interval_one s j i
  have v : #R ≤ i-j := interval_two s j i
  have := capacity s j i
  omega

theorem exceptions (e : 0 < #(core s j i)) :
    #{p ∈ SparseEnds.cut s j | ¬ready i p} ≤ 2*loss s j i ∧
      #{p ∈ antidiagonal s | ready i p ∧ ¬past j p} ≤ 2*loss s j i := by
  obtain ⟨q,h⟩ := card_pos.mp e
  simp only [core,SparseEnds.cut,mem_filter,mem_antidiagonal,past,ready] at h
  constructor
  · refine excess (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1) ?_ ?_
    · intro p hp g
      exact (mem_filter.mp hp).2 (mem_filter.mp g).2
    intro p hp
    simp only [SparseEnds.cut,mem_filter,mem_antidiagonal,past,ready] at hp
    omega
  refine excess (filter_subset ..) ?_ ?_
  · intro p hp g
    exact (mem_filter.mp hp).2.2 (mem_filter.mp (mem_filter.mp g).1).2
  intro p hp
  simp only [mem_filter,mem_antidiagonal,past,ready] at hp
  omega

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
