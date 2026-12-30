module
public import WordBases.FoldEndsLast

/-! The endpoint energies balance only if the two remaining digits agree. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def Single (a : ℕ) (v : List ℕ) : Prop :=
  ∃ j k, v = List.replicate j 0 ++ a :: List.replicate k 0

theorem Single.zero (h : Single a v) : Single a (0::v) := by
  obtain ⟨j,k,rfl⟩ := h
  exact ⟨j+1,k,by rw [List.replicate_succ,List.cons_append]⟩

theorem Single.sum (h : Single a v) : v.sum = a := by
  obtain ⟨j,k,rfl⟩ := h
  simp

theorem side_balance (z : ℝ) (a b : ℕ) :
    side z a * side z b ≤ (total z a b)^2 := by
  unfold total
  nlinarith only [sq_nonneg (side z a-side z b)]

theorem side_eq (hz : 0 < z) (h : side z a * side z b = (total z a b)^2) :
    a=b := by
  have h' : (side z a-side z b)^2=0 := by
    unfold total at h
    linarith
  have g : ((a:ℝ)-b)*z^2=0 := by
    have p := sq_eq_zero_iff.mp h'
    unfold side at p
    linarith
  have : (a:ℝ) = b := sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right (pow_ne_zero _ hz.ne'))
  exact_mod_cast this

theorem terminal (hz : 0 < z) (ha : 0 < a) (hw : 0 < w)
    (e : s+w=n+n) (g : i+1+k=n) :
    side z a * energy z i s (w::List.replicate k 0) ≤ z^2*(total z a w)^2 ∧
    (side z a * energy z i s (w::List.replicate k 0) = z^2*(total z a w)^2 →
       Single a (w::List.replicate k 0)) := by
  have p : side z a * energy z i s (w::List.replicate k 0) ≤ z^2*(side z a*side z w) := by
    rw [mul_left_comm (z^2)]
    exact mul_le_mul_of_nonneg_left (last_square hz hw e g) (side_pos z ha).le
  have q := mul_le_mul_of_nonneg_left (side_balance z a w) (sq_nonneg z)
  refine ⟨p.trans q,fun h => ?_⟩
  have l := side_eq hz (mul_left_cancel₀ (pow_ne_zero 2 hz.ne') (le_antisymm q (h ▸ p)))
  subst w
  exact ⟨0,k,rfl⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
