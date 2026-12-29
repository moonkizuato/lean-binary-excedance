module
public import WordBases.FoldSpaceFaces

/-! The operator at a positive site of digit w increases squared norm by at most the candidate rate to the power w. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {z B : K} {n m i a b w s x y l r : ℕ}

theorem transfer_norm (h : Rate z B) (low : z ≤ 1) (hw : 0<w)
    (i s : ℕ) (f : State → K) :
    (∑ p ∈ antidiagonal s,
      (∑ q ∈ antidiagonal (s+w), move z i p q * f q)^2) ≤
       B^w * ∑ q ∈ antidiagonal (s+w), f q^2 := by
  obtain ⟨u,v,hu,hv,hc,he⟩ := h.weights low hw (dimensions i s w)
  let a := fun q => if past i q then u else v
  let b := fun p => if ready i p then core (cols i s w) z u v else z*u
  have hz := h.pos.le
  refine schur _ _ (move z i) a b _ _ ?_ (fun p _ q _ => move_nn hz i p q)
    (fun _ hp => row_bound hp hz hu.le hv.le i w) ?_
  · intro q _
    unfold a
    split <;> assumption
  · intro q hq
    have hn : 0 ≤ core (cols i s w) z u v := by unfold core;positivity
    refine (col_bound hq hz hn (mul_nonneg hz hu.le) i).trans ?_
    unfold a
    split <;> assumption

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
