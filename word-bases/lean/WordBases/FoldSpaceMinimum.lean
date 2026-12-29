module
public import WordBases.FoldSpaceSlope

/-! At a local minimum of the convex sequence, one nonnegative value certifies all integer tests. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k n m : ℕ}

theorem left_min (up : Monotone (slope z B)) (le : slope z B k ≤ 0)
    (hn : n ≤ k+1) : score z B (k+1) ≤ score z B n := by
  suffices h : ∀ j : ℕ, n ≤ j → j ≤ k+1 → score z B j ≤ score z B n from
    h _ hn le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j hj ih =>
    intro h
    exact le_trans (sub_nonpos.mp ((up (show j≤k by omega)).trans le)) (ih (by omega))

theorem right_min (up : Monotone (slope z B)) (ge : 0 ≤ slope z B k)
    (hn : k ≤ n) : score z B k ≤ score z B n := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    exact ih.trans (sub_nonneg.mp (ge.trans (up h)))

structure Turn (z B : K) (k : ℕ) : Prop where
  pos : 0 < k
  left : k=1 ∨ slope z B (k-1) ≤ 0
  right : 0 ≤ slope z B k

theorem Turn.le (h : Turn z B k) (up : Monotone (slope z B)) (hn : 0 < n) :
    score z B k ≤ score z B n := by
  rcases le_or_gt k n with e|e
  · exact right_min up h.right e
  rcases h.left with f|f
  · omega
  have r := left_min up f (n:=n) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤k)] at r

theorem local_test (hb : 1<B) (small : 2*z^2 < B^2)
    (h : Turn z B k) : Tests z B ↔ 0 ≤ score z B k := by
  have p := zero_lt_one.trans hb
  constructor
  · intro q
    exact (score_test z p k).mpr (q k h.pos)
  intro u n hn
  exact (score_test z p n).mp (u.trans (h.le (increasing hb small).monotone hn))

theorem at_turn (hz : 0<z) (hb : 1<B) (small : 2*z^2 < B^2)
    (h : Turn z B k) (q : 0 ≤ score z B k) : Rate z B :=
  ⟨hz,hb.le,(local_test hb small h).mpr q⟩

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
