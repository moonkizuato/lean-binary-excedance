module
public import WordBases.FoldEndsBudget

/-! A completed square bounds the cost of an internal positive digit. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem Room.margin (h : Room z y) (g : 2 ≤ y) (x : ℝ) :
    (y-x)*y*x + 2*z^2*x^2 < y^2 := by
  have small := h.low
  have p : 0 < 4*(y-2*z^2) := by linarith
  have q : 0 < y := by linarith
  have u : 0 < 4*y-8*z^2-y^2 := by unfold Room at h;linarith
  apply (mul_lt_mul_iff_right₀ p).mp
  linarith only [sq_nonneg (2*(y-2*z^2)*x-y^2),mul_pos (pow_pos q 2) u]

def price (z : ℝ) (w : ℕ) :=
  (cost z w + root 2 ((cost z w)^2+8*z^2))/2

theorem price_spec (hz : 0 < z) (hw : 0 < w) :
    0 < price z w ∧ (price z w)^2=cost z w*price z w+2*z^2 := by
  have p := cost_pos hz hw
  obtain ⟨q,e⟩ := root_spec (by decide : 0 < 2) (by positivity : 0 < (cost z w)^2+8*z^2)
  rw [price]
  exact ⟨by positivity,by linarith only [e]⟩

theorem Room.price_lt (h : Room z y) (hz : 0 < z) (hw : 0 < w)
    (g : 2 ≤ y) (p : 0 < x) (e : y-x=cost z w) : price z w*x < y := by
  have u := h.margin g x
  rw [e] at u
  obtain ⟨q,f⟩ := price_spec hz hw
  have b : cost z w < price z w := by
    apply lt_of_mul_lt_mul_right _ q.le
    linarith [pow_pos hz 2]
  by_contra! bad
  have a : 0 < price z w*x+y-cost z w*x := by
    linarith [mul_lt_mul_of_pos_right b p]
  linarith only [mul_nonneg (sub_nonneg.mpr bad) a.le, u,
    congrArg (fun t => t*x^2) f]

theorem Room.saving (h : Room z (total z a (w+b))) (hz : 0 < z) (ha : 0 < a)
    (hw : 0 < w) (hb : 0 < b) :
    Room z (total z a b) ∧ price z w*total z a b < total z a (w+b) := by
  have k := total_step z a b w
  exact ⟨h.down (total_two z ha hb) (by linarith [cost_pos hz hw]),
    h.price_lt hz hw (total_two _ ha (by omega)) (total_ge _ ha hb) k⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
