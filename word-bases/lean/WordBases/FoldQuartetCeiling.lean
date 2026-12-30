module
public import WordBases.FoldQuartetPayment

/-! Fitting ends give the sharp smooth ceiling up to a quadratic error in the mesh. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem fits (h : Zone n z) (g : Layout n i j m a c)
    (w : peak z n/z^2 ≤ product z l k i j m a s c) :
    a ≤ i ∧ c ≤ m := by
  have d := small_penalty h g w
  rw [penalty] at d
  have q := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (loss s i j)) (sq_nonneg z)
  have v := mul_le_mul_of_nonneg_right h.low h.pos.le
  constructor
  · by_contra! e
    linarith only [d,q,v,h.pos,entry_short h.pos h.down e l,entry_le h.pos h.down g.hc k m]
  by_contra! e
  linarith only [d,q,v,h.pos,entry_short h.pos h.down e k,entry_le h.pos h.down g.ha l i]

def roof (z : ℝ) (i j m : ℕ) :=
  base z i j m + z^2*(SparseEnds.side z i+SparseEnds.side z m)

theorem fit_bound (h : Zone n z) (g : Layout n i j m a c)
    (w : peak z n/z^2 ≤ product z l k i j m a s c) :
    product z l k i j m a s c + penalty z l k i j m a s c ≤ roof z i j m := by
  obtain ⟨u,v⟩ := fits h g w
  refine (paid h g (localize h g w)).trans (add_le_add le_rfl
    ((sharp_single h.pos g.ha g.hc l k j s u v).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg z))))
  unfold SparseEnds.side
  have h₁ : (a:ℝ) ≤ i := by exact_mod_cast u
  have h₂ : (c:ℝ) ≤ m := by exact_mod_cast v
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg z),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg z)]

theorem roof_bound (h : Zone n z) (g : Layout n i j m a c) :
    roof z i j m ≤ target n z+z^4/2 := by
  have d : SparseEnds.side z i+SparseEnds.side z m =
      4+2*mid n z-4*z-(span z i j-mid n z) := by
    have u := g.total_width z
    unfold SparseEnds.side
    unfold rate at u
    linarith only [u]
  rw [roof,d,target]
  linarith only [base_bound h g,sq_nonneg (span z i j-mid n z+z^2)]

theorem tiny_penalty (h : Zone n z) (g : Layout n i j m a c)
    (w : peak z n/z^2 ≤ product z l k i j m a s c) :
    penalty z l k i j m a s c < z^2/5 := by
  have p := mul_le_mul_of_nonneg_right h.square (sq_nonneg z)
  linarith only [p,pow_pos h.pos 2,target_lower h,w,fit_bound h g w,roof_bound h g]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
