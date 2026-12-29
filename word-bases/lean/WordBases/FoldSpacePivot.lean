module
public import WordBases.FoldSpaceCrossing

/-! A trial base picks a spacing before the weight is known. Its sign test is equivalent to every spacing test. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k n m : ℕ}

structure Pivot (B : K) (k : ℕ) : Prop where
  pos : 0<k
  left : k=1 ∨ cross B (k-1) ≤ 0
  right : 0 ≤ cross B k

theorem pivot_exists (arch : ∀ x : K, ∃ n : ℕ, x<n) (hb : 1<B) :
    ∃ k : ℕ, Pivot B k := by
  obtain ⟨j,hj⟩ := arch (1/(B-1))
  have p := sub_pos.mpr hb
  have a := (div_lt_iff₀ p).mp hj
  have good : ∃ i : ℕ, 0 < i ∧ 0 ≤ cross B i := by
    refine ⟨j,?_,(cross_large hb a.le).le⟩
    by_contra! e
    rw [show j=0 by omega,Nat.cast_zero,zero_mul] at a
    exact zero_le_one.not_gt a
  let k := Nat.find good
  have g : 0<k ∧ 0 ≤ cross B k := Nat.find_spec good
  refine ⟨k,g.1,?_,g.2⟩
  by_cases e : k=1
  · exact Or.inl e
  right
  by_contra! bad
  have u : k ≤ k-1 := Nat.find_min' good ⟨by omega,bad.le⟩
  omega

theorem Pivot.leftward (hb : 1<B) (h : Pivot B k) (r : 0 ≤ residue z B k)
    (hn : 0<n) (le : n≤k) : 0 ≤ residue z B n := by
  suffices aux : ∀ j : ℕ, n ≤ j → j ≤ k → 0 ≤ residue z B j → 0 ≤ residue z B n from
    aux k le le_rfl r
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact fun _ a => a
  | succ j hj ih =>
    intro e a
    have f : cross B j ≤ 0 := by
      rcases h.left with g|g
      · omega
      exact ((cross_index hb).monotone (show j≤k-1 by omega)).trans g
    refine ih (by omega) (nonneg_of_mul_nonneg_right ?_ (pow_pos (zero_lt_one.trans hb) 2))
    rw [residue_step] at a
    linarith only [a,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) f]

theorem Pivot.rightward (hb : 1<B) (h : Pivot B k) (r : 0 ≤ residue z B k)
    (le : k≤n) : 0 ≤ residue z B n := by
  induction n,le using Nat.le_induction with
  | base => exact r
  | succ n e ih =>
    rw [residue_step]
    exact add_nonneg (mul_nonneg (sq_nonneg _) ih)
      (mul_nonneg (sq_nonneg _) (h.right.trans ((cross_index hb).monotone e)))

theorem single_test (hb : 1<B) (h : Pivot B k) :
    Tests z B ↔ 0 ≤ residue z B k := by
  refine ⟨fun t => sub_nonneg.mpr (t _ h.pos),fun r n hn => sub_nonneg.mp ?_⟩
  rcases le_total n k with e|e
  · exact h.leftward hb r hn e
  exact h.rightward hb r e

theorem one_inequality (arch : ∀ x : K, ∃ n : ℕ, x<n) (hz : 0<z) (hb : 1<B)
    (h : Pivot B k) : Dominates z B ↔ (k:K)*z^2*B^k+2*z^2 ≤ (B^k)^2 := by
  rw [exact_bound arch hz (zero_lt_one.trans hb),single_test hb h,residue,sub_nonneg]

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
