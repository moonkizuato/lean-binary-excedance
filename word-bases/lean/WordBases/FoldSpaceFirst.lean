module
public import WordBases.FoldSpaceNeighbors

/-! At the positive root for spacing one, a single cubic comparison decides global optimality. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k n m : ℕ}

theorem first_pair (hz : 0<z) (eq : B^2=z^2*B+2*z^2) :
    2*z^2*B^2+2*z^2 ≤ (B^2)^2 ↔ 2 ≤ B^3 := by
  have e : (B^2)^2-(2*z^2*B^2+2*z^2)=z^2*(B^3-2) := by
    linarith only [congrArg (fun x => x*B^2) eq]
  rw [← sub_nonneg,e]
  exact ⟨fun h => sub_nonneg.mp (nonneg_of_mul_nonneg_right h (pow_pos hz 2)),
    fun h => mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h)⟩

theorem first_test (hz : 0<z) (hb : 0<B) (eq : B^2=z^2*B+2*z^2) :
    Tests z B ↔ 2 ≤ B^3 := by
  constructor
  · intro h
    exact (first_pair hz eq).mp (by simpa using h 2 (by decide))
  intro g
  have up : 1<B := by
    by_contra! low
    linarith only [pow_le_one₀ (n:=3) hb.le low,g]
  have tight : score z B 1=0 := (score_zero z hb _).mpr (by simpa using eq)
  rw [neighbors hz up (by decide : 0<1) tight]
  exact ⟨Or.inl rfl,(score_test z hb _).mpr (by simpa using (first_pair hz eq).mpr g)⟩

theorem first_phase (arch : ∀ x : K, ∃ n : ℕ, x<n) (hz : 0<z) (hb : 0<B)
    (eq : B^2=z^2*B+2*z^2) : Dominates z B ↔ 2 ≤ B^3 := by
  rw [exact_bound arch hz hb,first_test hz hb eq]

theorem first_tie (hz : 0<z) (hb : 0<B) (eq : B^2=z^2*B+2*z^2) :
    score z B 2 = 0 ↔ B^3=2 := by
  have e : (B^2)^2-(2*z^2*B^2+2*z^2)=z^2*(B^3-2) := by
    linarith only [congrArg (fun x => x*B^2) eq]
  rw [score_zero z hb,Nat.cast_ofNat,← sub_eq_zero (a:=(B^2)^2),e,
    mul_eq_zero,or_iff_right (pow_pos hz 2).ne',sub_eq_zero]

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
