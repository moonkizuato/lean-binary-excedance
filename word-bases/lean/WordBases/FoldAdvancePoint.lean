module
public import WordBases.FoldAdvanceMajorant

/-! A point bound away from the first transition reduces the cost of two initial one-row steps. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem roof_large (hx : 6 ≤ x) : 6 ≤ roof x := by
  have h := (roof_spec (by linarith only [hx] : 0 ≤ x)).1 1
  rw [term_one] at h
  exact hx.trans h

theorem point_pair (p : Light n z) (hx : 6 ≤ scaled n z)
    (f : i+ls.length=n) (e : occupied ls=r+2) (a b : ℕ) :
    pointMass 1 z i a b ls ≤ 2*z^2*roof (scaled n z) := by
  have h := contribution p.pos
  have hz := p.pos
  have g := roof_large hx
  have h₁ : 0 < roof (scaled n z) := by linarith only [g]
  obtain ⟨l,w,ys,hw,c₀,rfl⟩ := extract e
  simp only [List.length_append,List.length_replicate,List.length_cons] at f
  have d : i+l+1+ys.length=n := by omega
  have t := p.cap_strip h (by omega : i+l < i+l+1) d (a+b+w)
  rw [point_skip]
  cases r with
  | zero =>
    refine (h.row hw (by positivity) (h.point_one c₀ (i+l+1)) a b).trans ?_
    have u : 9/8*roof (scaled n z)+2*z+4 ≤ 2*roof (scaled n z) :=
      by linarith only [g,p.low]
    linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg z),
      mul_le_mul_of_nonneg_left u (sq_nonneg z)]
  | succ r =>
    refine (h.row hw (by unfold rowCost; positivity) (p.point_bound h d c₀) a b).trans ?_
    have u : 9/8*roof (scaled n z)+12*z*roof (scaled n z) ≤ 2*roof (scaled n z) := by
      linarith only [h₁,mul_le_mul_of_nonneg_right p.low h₁.le]
    unfold rowCost
    linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg z),
      mul_le_mul_of_nonneg_left u (sq_nonneg z)]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance
