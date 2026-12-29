module
public import WordBases.FoldSpaceTouch
public import WordBases.FoldSpaceSearch

/-! At a tight spacing, the two neighbors suffice. Two different tight spacings must be consecutive. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k n m : ℕ}

theorem neighbors (hz : 0<z) (hb : 1<B) (hk : 0<k) (eq : score z B k=0) :
    Tests z B ↔ (k=1 ∨ 0 ≤ score z B (k-1)) ∧ 0 ≤ score z B (k+1) := by
  have p := zero_lt_one.trans hb
  constructor
  · intro t
    refine ⟨?_,(score_test z p (k+1)).mpr (t _ (by omega))⟩
    by_cases e : k=1
    · exact Or.inl e
    exact Or.inr ((score_test z p (k-1)).mpr (t _ (by omega)))
  rintro ⟨a,b⟩
  have s := tight_small hz hb hk eq a
  have h : Turn z B k := by
    refine ⟨hk,?_,by rw [slope,eq,sub_zero];exact b⟩
    rcases a with rfl|q
    · exact Or.inl rfl
    right
    rwa [slope,Nat.sub_add_cancel hk,eq,sub_nonpos]
  exact (local_test hb s h).mpr eq.ge

theorem adjacent (hz : 0<z) (hb : 1<B) (t : Tests z B)
    (hk : 0<k) (lt : k<n) (a : score z B k=0) (b : score z B n=0) : n=k+1 := by
  by_contra bad
  have p := zero_lt_one.trans hb
  have up := increasing hb (necessary hz p t)
  have first := (score_test z p (k+1)).mpr (t _ (by omega))
  have last := (score_test z p (n-1)).mpr (t _ (by omega))
  have r := up (show k<n-1 by omega)
  rw [slope,slope,Nat.sub_add_cancel (by omega : 1≤n),a,b] at r
  linarith only [r,first,last]

theorem sharp_neighbors (arch : ∀ x : K, ∃ n : ℕ, x<n)
    (hz : 0<z) (hb : 1<B) (hk : 0<k)
    (eq : (B^k)^2=(k:K)*z^2*B^k+2*z^2) :
    Dominates z B ↔
      (k=1 ∨ ((k-1:ℕ):K)*z^2*B^(k-1)+2*z^2 ≤ (B^(k-1))^2) ∧
      ((k+1:ℕ):K)*z^2*B^(k+1)+2*z^2 ≤ (B^(k+1))^2 := by
  have p := zero_lt_one.trans hb
  rw [exact_bound arch hz p,neighbors hz hb hk ((score_zero z p k).mpr eq),
      score_test z p, score_test z p]

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
