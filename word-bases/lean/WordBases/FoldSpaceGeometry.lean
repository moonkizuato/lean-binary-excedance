module
public import WordBases.FoldSpaceWeights

/-! Active and advanced endpoints are the two central sets. A single cut always joins a central vertex and an exterior vertex. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {n : ℕ}

abbrev State := ℕ × ℕ
abbrev ready (i : ℕ) (p : State) := p.1 ≤ i ∧ p.2 ≤ i
abbrev past (i : ℕ) (p : State) := i < p.1 ∧ i < p.2
abbrev edge (i : ℕ) (p q : State) :=
  (p.1=q.1 ∧ p.2 ≤ i ∧ i < q.2) ∨ (p.2=q.2 ∧ p.1 ≤ i ∧ i < q.1)

variable {i s w : ℕ} {p q : State}

def rows (i s w : ℕ) := if s≤2*i ∧ 2*i+2≤s+w then 2*i+1-s else 0
def cols (i s w : ℕ) := if s≤2*i ∧ 2*i+2≤s+w then s+w-(2*i+1) else 0

theorem dimensions (i s w : ℕ) :
    rows i s w=0 ∧ cols i s w=0 ∨
    0<rows i s w ∧ 0<cols i s w ∧ rows i s w+cols i s w=w := by
  unfold rows cols
  split <;> omega

theorem incoming (h : q ∈ antidiagonal (s+w)) (k : past i q) :
    #{p ∈ antidiagonal s | ready i p} ≤ rows i s w := by
  rw [mem_antidiagonal] at h
  conv_rhs => rw [← card_range (rows i s w)]
  refine card_le_card_of_injOn (fun p => i-p.1) ?_ ?_
  · intro p hp
    simp only [mem_coe,mem_filter,mem_antidiagonal] at hp
    simp only [mem_coe,mem_range,rows]
    unfold ready at hp
    unfold past at k
    split <;> omega
  · intro p hp a ha eq
    simp only [mem_coe,mem_filter,mem_antidiagonal,ready] at hp ha
    dsimp at eq
    exact Prod.ext (by omega) (by omega)

theorem outgoing (h : p ∈ antidiagonal s) (k : ready i p) (w : ℕ) :
    #{q ∈ antidiagonal (s+w) | past i q} ≤ cols i s w := by
  rw [mem_antidiagonal] at h
  conv_rhs => rw [← card_range (cols i s w)]
  refine card_le_card_of_injOn (fun q => q.1-(i+1)) ?_ ?_
  · intro q hq
    simp only [mem_coe,mem_filter,mem_antidiagonal] at hq
    simp only [mem_coe,mem_range,cols]
    unfold past at hq
    unfold ready at k
    split <;> omega
  · intro p hp a ha eq
    simp only [mem_coe,mem_filter,mem_antidiagonal,past] at hp ha
    dsimp at eq
    exact Prod.ext (by omega) (by omega)

theorem toggle (h : edge i p q) : ready i p ↔ ¬past i q := by
  unfold ready past
  unfold edge at h
  omega

theorem singles_out (p : State) (i n : ℕ) :
    #{q ∈ antidiagonal n | edge i p q} ≤ if ready i p then 2 else 1 := by
  conv_rhs => rw [← card_range (if ready i p then 2 else 1)]
  refine card_le_card_of_injOn (fun q => if ready i p ∧ p.1≠q.1 then 1 else 0) ?_ ?_
  · intro q hq
    simp only [mem_coe,mem_range]
    split_ifs <;> omega
  · intro q hq r hr eq
    simp only [mem_coe,mem_filter,mem_antidiagonal,edge] at hq hr
    dsimp only [ready] at eq
    split_ifs at eq <;> exact Prod.ext (by omega) (by omega)

theorem singles_in (q : State) (i n : ℕ) :
    #{p ∈ antidiagonal n | edge i p q} ≤ if past i q then 2 else 1 := by
  conv_rhs => rw [← card_range (if past i q then 2 else 1)]
  refine card_le_card_of_injOn (fun p => if past i q ∧ p.1≠q.1 then 1 else 0) ?_ ?_
  · intro p hp
    simp only [mem_coe,mem_range]
    split_ifs <;> omega
  · intro p hp r hr eq
    simp only [mem_coe,mem_filter,mem_antidiagonal,edge] at hp hr
    dsimp only [past] at eq
    split_ifs at eq <;> exact Prod.ext (by omega) (by omega)

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
