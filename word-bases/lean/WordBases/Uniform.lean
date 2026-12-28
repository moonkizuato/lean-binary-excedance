module

public import WordBases.Affine

/-! Infinitely many different bases even if every weight is maximal. -/
@[expose] public section
namespace WordBases
open SequenceProofs RisingRows

def equalAnchors : Fin 4 → ℕ := ![27,29,30,58]

def equalFive (t : ℕ) := front equalAnchors (stretch 5 22 t)

set_option maxHeartbeats 4000000 in
private theorem fixed_det (a : ℕ) (h : a = 22 ∨ a = 54) :
    volumeAt equalAnchors a = -1 := by
  rcases h with rfl|rfl <;>
    rw [volumeAt, Matrix.det_succ_row_zero, Fin.sum_univ_five] <;>
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four] <;>
    decide +kernel

theorem equalFive_weight (t : ℕ) (i : Fin 5) : wt (equalFive t i) = 4 := by
  cases i using Fin.cases with
  | zero =>
    simp only [equalFive,front,Fin.cons_zero,stretch_weight (by decide : 22 < 2^5)]
    decide +kernel
  | succ i =>
    simp only [equalFive,front,Fin.cons_succ]
    revert i
    decide +kernel

theorem equalFive_det (t : ℕ) : (blockMatrix (equalFive t)).det = -1 := by
  change volumeAt equalAnchors (stretch 5 22 t) = -1
  rw [stretch_det (by decide : 22 < 2^5),fixed_det (2^5+22) (Or.inr rfl),fixed_det _ (Or.inl rfl)]
  ring

theorem equalFive_unit (t : ℕ) : Sharp.IsUnitFamily (equalFive t) := by
  rw [unit_iff_blocks,equalFive_det]
  exact ⟨fun i => by rw [equalFive_weight]; decide,by decide⟩

theorem equalFive_inj : Function.Injective (fun t => codes (equalFive t)) := by
  intro s t e
  have mem : stretch 5 22 s ∈ codes (equalFive t) := by
    change codes (equalFive s) = codes (equalFive t) at e
    rw [← e]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
  cases i using Fin.cases with
  | zero =>
    simp only [equalFive,front,Fin.cons_zero,stretch] at hi
    exact (Nat.pow_right_injective (by decide : 1 < 2)) (show 2^s = 2^t by omega)
  | succ i =>
    simp only [equalFive,front,Fin.cons_succ,stretch] at hi
    have h : equalAnchors i = 27 ∨ equalAnchors i = 29 ∨ equalAnchors i = 30 ∨ equalAnchors i = 58 := by
      clear hi
      revert i
      decide
    omega

def equalTower : (k : ℕ) → ℕ → Fin (5+k) → ℕ
  | 0, t => equalFive t
  | k+1, t => raiseAll (equalTower k t)

theorem equalTower_unit (k t : ℕ) : Sharp.IsUnitFamily (equalTower k t) := by
  induction k with
  | zero => exact equalFive_unit t
  | succ k ih => exact raise_unit ih

theorem equalTower_weight (k t : ℕ) (i : Fin (5+k)) : wt (equalTower k t i) = 4+k := by
  induction k with
  | zero => exact equalFive_weight t i
  | succ k ih =>
    have e : 5+k = 4+k+1 := by omega
    have aux {n : ℕ} {X : Fin n → ℕ} {m : ℕ} (eq : n = m+1) (hw : ∀ j, wt (X j) = m) :
        ∀ j, wt (raiseAll X j) = m+1 := by
      subst n
      exact raise_same hw
    exact aux e ih i

theorem equalTower_inj (k : ℕ) : Function.Injective (fun t => codes (equalTower k t)) := by
  induction k with
  | zero => exact equalFive_inj
  | succ k ih =>
    intro s t e
    apply ih
    exact raise_injective e

/-- Unordered bases on a single Hamming level. -/
def uniformBases (m : ℕ) : Set (Finset ℕ) :=
  {S | ∃ W : Fin m → ℕ, Sharp.IsUnitFamily W ∧ (∀ i, wt (W i) = m-1) ∧ S = codes W}

theorem uniform_infinite {m : ℕ} (hm : 5 ≤ m) : (uniformBases m).Infinite := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (equalTower_inj k))
  rintro _ ⟨t,rfl⟩
  exact ⟨_,equalTower_unit k t,fun i => by rw [equalTower_weight]; omega,rfl⟩

end WordBases
