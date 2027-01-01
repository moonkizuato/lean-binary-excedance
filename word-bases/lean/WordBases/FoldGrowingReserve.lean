module
public import WordBases.FoldGrowingPair

/-! Reserve a quarter of the lost positions. If the adjusted first term matters, both successive links must be nonempty. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
open Finset
noncomputable section
variable {z x y u v C α t R A W G D Y L H : ℝ} {B i j a b w k n d q r s l m h o c f : ℕ}
  {ls ys : List ℕ}
open Moment SparseEnds

theorem meaningful (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ L) (hd : 0 ≤ D)
    (e : L+D=y) (ha : 0 ≤ A) (b : A ≤ 9/8*roof x)
    (m₀ : 3/8*roof (x+y) < (L+D/4)*A) :
    0 < L ∧ 1/4 ≤ y ∧ 3/8*roof x < A := by
  have w := roof_pos hx
  have r := roof_pos (add_nonneg hx hy)
  have a := roof_step hx hy
  have g := roof_mono hx (by linarith only [hy] : x ≤ x+y)
  have p : 3/8*roof (x+y) < y*A :=
    m₀.trans_le (mul_le_mul_of_nonneg_right (by linarith only [e,hd]) ha)
  have f := mul_le_mul_of_nonneg_left b hy
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    have u : L+D/4=y/4 := by linarith only [bad,e,hs]
    rw [u] at m₀
    linarith only [m₀,a,f,r]
  · by_contra! bad
    linarith only [p,f,g,w,mul_le_mul_of_nonneg_right bad.le w.le]
  by_contra! bad
  linarith only [p,a,mul_le_mul_of_nonneg_left bad hy]

theorem Light.small_term (p : Light n z) (hx : 0 ≤ x)
    (f : A ≤ L*W+4*z*R) (g : R ≤ 2*roof x)
    (m₀ : (L+D/4)*W ≤ 3/8*roof x) :
    A+D/4*W ≤ roof x/2 := by
  linarith only [f,m₀,mul_le_mul_of_nonneg_left g p.pos.le,
    mul_le_mul_of_nonneg_right p.low (roof_pos hx).le,roof_pos hx]

theorem Light.must_fill (p : Light n z) (hx : 0 ≤ x)
    (f : A ≤ slots z s j i * W+4*z*R) (g : R ≤ 2*roof x)
    (m₀ : 3/8*roof x < A) : 0 < #(core s j i) := by
  by_contra! bad
  rw [slots,Nat.eq_zero_of_le_zero bad,Nat.cast_zero,zero_mul,zero_mul,zero_add] at f
  linarith only [f,m₀,mul_le_mul_of_nonneg_left g p.pos.le,
    mul_le_mul_of_nonneg_right p.low (roof_pos hx).le,roof_pos hx]

theorem Light.absorb_pair (p : Light n z) (hx : 0 ≤ x) (hy : 1/4 ≤ y)
    (hd : 0 ≤ D) (hv : 0 ≤ v) (e : L+D=y) (m₀ : 3/8 * roof x < A)
    (b : W ≤ 2*roof x) (w₀ : 0 ≤ W) (g : R ≤ 2*roof (x+y)) :
    L*A + 8*z*(D+v)*W + 16*z^2*R + D/4*A ≤
      y*(A+v/4*W) + 32*z^2*roof (x+y) := by
  have r₀ : 8*z*W ≤ 3/4*A := by
    linarith only [m₀,mul_le_mul_of_nonneg_left b p.pos.le,roof_pos hx,
      mul_le_mul_of_nonneg_right p.low (roof_pos hx).le]
  have s₀ : 8*z ≤ y/4 := by linarith only [p.low,hy]
  linarith only [mul_le_mul_of_nonneg_left r₀ hd,
    mul_le_mul_of_nonneg_right s₀ (mul_nonneg hv w₀),
    mul_le_mul_of_nonneg_left g (sq_nonneg z),congrArg (· * A) e]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth
