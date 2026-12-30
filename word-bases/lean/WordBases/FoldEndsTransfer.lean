module
public import WordBases.FoldEndsScalar

/-! A single digit of size w has operator norm at most the positive root at mean width w/2. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem weights (hz : 0 < z) (hw : 0 < w)
    (dims : a=0 ∧ b=0 ∨ 0 < a ∧ 0 < b ∧ a+b=w) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
      core a z (core b z u v) (z*u) ≤ (price z w)^2*u ∧
      z*core b z u v ≤ (price z w)^2*v := by
  obtain ⟨p,e⟩ := price_spec hz hw
  have t := mul_pos (cost_pos hz hw) p
  rcases dims with ⟨rfl,rfl⟩ | ⟨l,r,h⟩
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_,?_⟩ <;> simp only [core,Nat.cast_zero] <;>
      linarith only [e,t]
  have f : (a:ℝ)+b=w := by exact_mod_cast h
  have g : (a:ℝ)*b ≤ ((w:ℝ)/2)^2 := by rw [← f];linarith [sq_nonneg ((a:ℝ)-b)]
  have q : (a:ℝ)*z^2*((b:ℝ)*z^2*(price z w)^2) ≤ ((price z w)^2-2*z^2)^2 := by
    rw [show (price z w)^2-2*z^2=cost z w*price z w by linarith, cost]
    linarith only [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ z^4*(price z w)^2)]
  refine ⟨(price z w)^2-2*z^2,z*b*z^2,by linarith,by positivity,?_,?_⟩
  · unfold core
    linarith only [q]
  · unfold core
    exact le_of_eq (by ring)

theorem operator (hz : 0 < z) (hw : 0 < w) (i s : ℕ) (f : State → ℝ) :
    (∑ p ∈ antidiagonal s,
      (∑ q ∈ antidiagonal (s+w), move z i p q * f q)^2) ≤
       (price z w)^2 * ∑ q ∈ antidiagonal (s+w), f q^2 := by
  obtain ⟨u,v,hu,hv,hc,he⟩ := weights hz hw (dimensions i s w)
  let a := fun q => if past i q then u else v
  let b := fun p => if ready i p then core (cols i s w) z u v else z*u
  refine schur _ _ (move z i) a b _ _ ?_ (fun p _ q _ => move_nn hz.le i p q)
    (fun _ hp => row_bound hp hz.le hu.le hv.le i w) ?_
  · intro q _
    unfold a
    split <;> assumption
  · intro q hq
    have hn : 0 ≤ core (cols i s w) z u v := by unfold core;positivity
    refine (col_bound hq hz.le hn (mul_nonneg hz.le hu.le) i).trans ?_
    unfold a
    split <;> assumption

theorem step (hz : 0 < z) (hw : 0 < w) (i s : ℕ) (v : List ℕ) :
    energy z i s (w::v) ≤ (price z w)^2 * energy z (i+1) (s+w) v := by
  refine le_of_eq_of_le ?_ (operator hz hw i s (fun q => flow z (i+1) q.1 q.2 v))
  unfold energy
  refine sum_congr rfl (fun p hp => ?_)
  rw [flow_transfer z _ _ _ _ hw,mem_antidiagonal.mp hp]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
