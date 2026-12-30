module
public import WordBases.FoldDilutePoint

/-! The estimate on a restricted diagonal has a main term depending only on the number of remaining marks and the available length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ}

open SparseEnds Moment

theorem Estimate.advance (h : Regime B n z) (c : Estimate B n z (i+1) ls)
    (g : i < n) (hw : 0 < w) : Estimate B n z i (w::ls) := by
  have hx := distance_nonneg z g
  have hz := h.pos
  have a := h.le i
  have d := c.bound i (by omega)
  have e := c.main i (by omega)
  have f (D : Finset State) (s k : ℕ) (sub : D ⊆ antidiagonal s)
      (count : #{p ∈ D | ready i p} ≤ k) {m : ℝ}
      (upper : SparseEnds.volume z (i+1) ls (SparseEnds.cut (s+w) i) ≤ m) :
      SparseEnds.volume z i (w::ls) D ≤ (k:ℝ)*z^2*m+2*z*ceiling B := by
    refine (volume_step hz hw sub count ls).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left upper (by positivity))
      (mul_le_mul_of_nonneg_left (c.full _) (by positivity))
  constructor
  · intro s
    have u := h.absorb hx (show 0 ≤ ((i+1:ℕ):ℝ)*z^2 by positivity) a
    rw [full_distance] at u
    exact (f _ s _ (by rfl) (whole_count s i) (d _)).trans
      (u.trans (cushion_le h.bound (by positivity) h.size))
  · intro j p s
    rw [shift_distance z n p]
    exact (f _ s _ (filter_subset ..) (cut_count s i j) (d _)).trans
      (h.absorb hx (by positivity) a)
  · intro j p s
    rw [occupied,ite_eq_right hw.ne',Nat.add_comm 1,shift_distance z n p]
    exact (f _ s _ (filter_subset ..) (cut_count s i j) (e _)).trans
      (h.advance hx (by positivity) a _)
  intro b r
  rw [occupied,ite_eq_right hw.ne',Nat.add_comm 1]
  exact (row_step hz hw (single_nn B hz _) c.row b r).trans
    ((add_le_add_left (mul_le_mul_of_nonneg_left ((d _).trans (h.capped g)) (sq_nonneg z)) _).trans
      (h.single_step _))

theorem Estimate.skip (c : Estimate B n z (i+1) ls) : Estimate B n z i (0::ls) := by
  have g (D : Finset State) : SparseEnds.volume z i (0::ls) D =
      SparseEnds.volume z (i+1) ls D := by
    simp only [SparseEnds.volume,flow_zero]
  constructor
  · intro s
    rw [g]
    exact c.full s
  · intro j e s
    rw [g]
    exact c.bound j (by omega) s
  · intro j e s
    rw [g,occupied,ite_eq_left rfl,zero_add]
    exact c.main j (by omega) s
  intro a b
  rw [flow_zero,occupied,ite_eq_left rfl,zero_add]
  exact c.row a b

theorem estimate (h : Regime B n z) (e : i+ls.length=n) :
    Estimate B n z i ls := by
  induction ls generalizing i with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at e
    subst i
    exact Estimate.initial h
  | cons w ls ih =>
    rw [List.length_cons] at e
    have c := ih (show i+1+ls.length=n by omega)
    rcases Nat.eq_zero_or_pos w with rfl|p
    · exact c.skip
    exact c.advance h (by omega) p

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute
