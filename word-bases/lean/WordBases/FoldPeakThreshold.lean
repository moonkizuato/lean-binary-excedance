module
public import WordBases.FoldPeakCritical

/-! Every positive real weight. The uniform finite bound is equivalent to its three-site test. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem positive_of_ge (p : critical ≤ z) : 0 < z :=
  critical_spec.1.trans_le p

theorem maximum (p : critical ≤ z) (v : List ℕ) :
    Spacing.mass z v ≤ A z v.length := by
  have hz := positive_of_ge p
  rcases le_total z 1 with e|e
  · exact Zone.maximum ⟨hz,e,(critical_le hz).mp p⟩ v
  rw [← value]
  exact maximum_high e v

theorem peak_value (p : critical ≤ z) (n : ℕ) : peak z n = A z n := by
  obtain ⟨_,f,v,r,g⟩ := peak_spec (positive_of_ge p) n
  refine le_antisymm ?_ ?_
  · rw [← g,← r]
    exact maximum p v
  rw [← value]
  exact f _ List.length_replicate

theorem equality (p : critical ≤ z) (v : List ℕ) :
    Spacing.mass z v = A z v.length ↔
      v=List.replicate v.length 2 ∨ (z=critical ∧ v=[3,0,3]) := by
  have hz := positive_of_ge p
  rcases le_total z 1 with e|e
  · rw [Zone.equality ⟨hz,e,(critical_le hz).mp p⟩,Shape,critical_eq hz]
  have ne := (separated.2.trans_le e).ne'
  rw [← value,unique_high e]
  simp [ne]

theorem maximizers (p : critical ≤ z) (v : List ℕ) :
    Spacing.mass z v = peak z v.length ↔
      v=List.replicate v.length 2 ∨ (z=critical ∧ v=[3,0,3]) := by
  rw [peak_value p,equality p]

theorem obstruction (hz : 0 < z) :
    A z 3 < Spacing.mass z [3,0,3] ↔ z < critical := by
  rw [← sub_neg,gap_three,critical_lt hz]
  constructor
  · intro e
    exact lt_of_not_ge (fun p => e.not_ge (mul_nonneg (sq_nonneg _) p))
  exact mul_neg_of_pos_of_neg (pow_pos hz 2)

theorem finite_test (hz : 0 < z) :
    (∀ v : List ℕ, Spacing.mass z v ≤ A z v.length) ↔
    Spacing.mass z [3,0,3] ≤ A z 3 := by
  refine ⟨fun h => h _,fun e => maximum ?_⟩
  exact not_lt.mp (fun r => e.not_gt ((obstruction hz).mpr r))

theorem all_lengths (hz : 0 < z) :
    (∀ n : ℕ, peak z n = Spacing.mass z (List.replicate n 2)) ↔ critical ≤ z := by
  constructor
  · intro h
    have e := (peak_spec hz 3).2.1 [3,0,3] rfl
    rw [h,value] at e
    exact not_lt.mp (fun r => e.not_gt ((obstruction hz).mpr r))
  intro p n
  rw [peak_value p,value]

theorem all_unique (hz : 0 < z) :
    (∀ v : List ℕ, Spacing.mass z v = peak z v.length ↔ v=List.replicate v.length 2) ↔
    critical < z := by
  constructor
  · intro h
    have p := (all_lengths hz).mp (fun n => by
      have q := h (List.replicate n 2)
      rw [List.length_replicate] at q
      exact (q.mpr rfl).symm)
    refine p.eq_or_lt.resolve_left (fun eq => ?_)
    subst z
    have q := (h [3,0,3]).mp ((maximizers le_rfl _).mpr (Or.inr ⟨rfl,rfl⟩))
    contradiction
  intro p v
  rw [maximizers p.le]
  simp [p.ne']

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
