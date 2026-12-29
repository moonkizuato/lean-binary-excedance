module
public import WordBases.FoldSpaceMinimum

/-! A successful search for the first nonnegative forward difference is guaranteed in every Archimedean ordered field. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k n m : ℕ}

theorem positive_slope (hb : 1<B) (h : z^2 < B^n*(B-1)) : 0<slope z B n := by
  have p := zero_lt_one.trans hb
  apply pos_of_mul_pos_left _ (pow_pos p (n+1)).le
  rw [slope_mul z p]
  have a := mul_lt_mul_of_pos_right h (pow_pos p (n+1))
  have b := mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg z)
  linarith only [a,b]

theorem turn_exists (arch : ∀ x : K, ∃ n : ℕ, x<n) (z : K) (hb : 1<B) :
    ∃ k : ℕ, Turn z B k := by
  obtain ⟨j,hj⟩ := unbounded arch hb (z^2/(B-1))
  have good : ∃ i : ℕ, 0 < i ∧ 0 ≤ slope z B i := by
    refine ⟨j+1,Nat.succ_pos j,(positive_slope hb ?_).le⟩
    exact (div_lt_iff₀ (sub_pos.mpr hb)).mp
      (hj.trans_le (pow_le_pow_right₀ hb.le (Nat.le_succ j)))
  let k := Nat.find good
  have g : 0<k ∧ 0 ≤ slope z B k := Nat.find_spec good
  refine ⟨k,g.1,?_,g.2⟩
  by_cases e : k=1
  · exact Or.inl e
  right
  by_contra! bad
  have u : k ≤ k-1 := Nat.find_min' good ⟨by omega,bad.le⟩
  omega

theorem necessary (hz : 0<z) (hb : 0<B) (t : Tests z B) : 2*z^2 < B^2 := by
  have q : z^2*B+2*z^2 ≤ B^2 := by simpa using t 1 (by decide)
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (mul_pos (pow_pos hz 2) hb)) q

theorem finite_test (arch : ∀ x : K, ∃ n : ℕ, x<n) (hz : 0<z) (hb : 0<B) :
    Dominates z B ↔ 1<B ∧ 2*z^2<B^2 ∧ ∃ k : ℕ, Turn z B k ∧ 0 ≤ score z B k := by
  rw [exact_bound arch hz hb]
  constructor
  · intro t
    have p := tests_strict arch hz hb t
    obtain ⟨k,hk⟩ := turn_exists arch z p
    exact ⟨p,necessary hz hb t,k,hk,(score_test z hb k).mpr (t k hk.pos)⟩
  rintro ⟨p,g,k,hk,a⟩
  exact (local_test p g hk).mpr a

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
